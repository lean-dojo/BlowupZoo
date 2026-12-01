/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import Mathlib.Analysis.Complex.ExponentialBounds

public import AffineCore.Cascade.Statement.Propagator
import AffineCore.Skeleton.Framework.StageAnalysis.Facets
import AffineCore.Cascade.Framework.PropagatorExists
import AffineCore.Cascade.Construction.PropagatorBoundWindowData
import AffineCore.Skeleton.Framework.StageAux.ReadoutAlong
import CAS.CEGA

/-!
# Proposition 5.1 (c): the propagator of the amplitude system is bounded

The amplitude pair `Ytop = (Θ_m, Ω̂_m)` of stage `m` solves `Y' = calA Y` with
`calA = [[0, â], [b̂, 0]]`. Proposition 5.1 (c) bounds every pre-propagator `R` of this system on
the layer frame by `‖R t t'‖ ≤ C_R wt(t) / wt(t')` (hypothesis H4 of the cascade), given the
propagator hypotheses `PropagatorHyps`: H0', H1, H2, H3, H8, the facts of Section 2 and the layer
data (`PropagatorBoundStatement.proof`). The proof identifies the hatted coefficients with the stage
coefficients `acoef`, `bcoef` read off Lemma S.
-/

public section

noncomputable section
open Real Set MeasureTheory intervalIntegral
open scoped ContDiff Topology

namespace AffineCore.Cascade

open BoussinesqBlowup
open AffineCore.StageAnalysis

namespace PropagatorBoundStatement

/-- First coordinate of the amplitude matrix: `(calA v)₀ = â v₁`. -/
private theorem p51c_calA_apply0 (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (S : SkeletonReadout) (m : ℕ)
    (t : ℝ) (v : R2) : (calA P N1 k S m t v) 0 = aHat P N1 k S m t * v 1 := by
  unfold calA
  rw [(Mat2.ofEntries_apply _ _ _ _ v).1]
  ring

/-- Second coordinate of the amplitude matrix: `(calA v)₁ = b̂ v₀`. -/
private theorem p51c_calA_apply1 (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (S : SkeletonReadout) (m : ℕ)
    (t : ℝ) (v : R2) : (calA P N1 k S m t v) 1 = S.bhat m t * v 0 := by
  unfold calA
  rw [(Mat2.ofEntries_apply _ _ _ _ v).2]
  ring

/-- The first coordinate of `Ytop` is `Θ_m`. -/
theorem p51c_Ytop_apply0 (S : SkeletonReadout) (P : DesignParams) (N1 : ℝ) (m : ℕ) (t : ℝ) :
    (S.Ytop P N1 m t) 0 = S.Theta m t := by
  simp [SkeletonReadout.Ytop, Mat2.e_apply]

/-- The second coordinate of `Ytop` is the rescaled vorticity `Ω̂_m`. -/
theorem p51c_Ytop_apply1 (S : SkeletonReadout) (P : DesignParams) (N1 : ℝ) (m : ℕ) (t : ℝ) :
    (S.Ytop P N1 m t) 1 = S.OmegaHat P N1 m t := by
  simp [SkeletonReadout.Ytop, Mat2.e_apply]

/-- The hatted coefficient `â` is `N_m / σ_{m-1}` times the stage coefficient `acoef`. -/
private theorem p51c_aHat_eq_scale (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout)
    (m : ℕ) (t : ℝ) (hN : N P N1 m ≠ 0) (hσ : S.sigma (m - 1) ≠ 0) (hz : ‖S.zeta m t‖ ≠ 0) :
    aHat P N1 k S m t = (N P N1 m / S.sigma (m - 1)) * S.acoef P N1 k m t := by
  unfold aHat cOne kap SkeletonReadout.acoef
  field_simp

/-- The hatted coefficient `b̂` is the stage coefficient `bcoef` divided by `N_m / σ_{m-1}`. -/
private theorem p51c_bhat_eq_scale (P : DesignParams) (N1 : ℝ) (S : SkeletonReadout) (m : ℕ) (t : ℝ)
    (hN : N P N1 m ≠ 0) (hσ : S.sigma (m - 1) ≠ 0) :
    S.bhat m t = S.bcoef P N1 m t / (N P N1 m / S.sigma (m - 1)) := by
  unfold SkeletonReadout.bhat SkeletonReadout.bcoef
  field_simp

/-- Under the facts of Lemma S and `ε < 1`, the coefficient `aHat` agrees with the readout `ahat` on
the window. -/
theorem p51c_aHat_eq_ahat {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} (hS : ReadoutFacts W P ε N1 k S) {m : ℕ} (hm : 1 ≤ m) (hε : ε < 1)
    {t : ℝ} (ht : t ∈ S.Iwin m) : aHat P N1 k S m t = S.ahat P N1 k m t := by
  have hz : 0 < ‖S.zeta m t‖ :=
    (show (0 : ℝ) < 1 - ε by linarith).trans_le (hS.zeta_window_eps hm ht).1
  unfold aHat cOne kap SkeletonReadout.ahat
  rw [Skeleton.StageAux.ReadoutAlong.readout_inner_perp_Gbelow P N1 k S m t
    (hS.zeta_polar hm ht).1]
  field_simp

/-- The frequency of a layer scale has `log N ≥ 1`. -/
private theorem p51c_one_le_log_N (Sc : CascadeClasses.Scales) : 1 ≤ Real.log Sc.N := by
  have hN : 1 < Sc.N := Sc.one_lt_N
  have hN0 : 0 < Sc.N := one_pos.trans hN
  have hN1 : 0 < Sc.N - 1 := by linarith
  have hℓ : 0 < Sc.ell := Sc.ell_pos
  have hQ : (201 : ℝ) ≤ Sc.Q := Sc.Q_ge
  have hQ0 : 0 < Sc.Q := by linarith
  have h1 : Sc.ell ≤ (Sc.N - 1) / Sc.N := by
    rw [le_div_iff₀ hN0]; linarith [Sc.ell_N]
  have h2 : Sc.N / (Sc.N - 1) ≤ Sc.ell⁻¹ := by
    rw [← inv_div]; exact inv_anti₀ hℓ h1
  have h3 : Sc.N / (Sc.N - 1) ≤ Sc.N ^ ((5 : ℝ) / Sc.Q) :=
    (h2.trans Sc.ellInv_le_piL).trans Sc.piL_le_N_rpow
  have h4 : Real.log (Sc.N / (Sc.N - 1)) ≤ (5 / Sc.Q) * Real.log Sc.N := by
    rw [← Real.log_rpow hN0]
    exact Real.log_le_log (div_pos hN0 hN1) h3
  have h5 : 1 / Sc.N ≤ Real.log (Sc.N / (Sc.N - 1)) := by
    have h := Real.log_le_sub_one_of_pos (div_pos hN1 hN0)
    have e1 : Real.log (Sc.N / (Sc.N - 1)) = -Real.log ((Sc.N - 1) / Sc.N) := by cas
    have e : (Sc.N - 1) / Sc.N - 1 = -(1 / Sc.N) := by field_simp; ring
    linarith [h, e, e1]
  have h6 : Sc.Q / (5 * Sc.N) ≤ Real.log Sc.N := by
    have h54 : 1 ≤ 5 / Sc.Q * Real.log Sc.N * Sc.N := (div_le_iff₀ hN0).mp (h5.trans h4)
    rw [div_le_iff₀ (by positivity)]
    have e : Sc.Q * (5 / Sc.Q * Real.log Sc.N * Sc.N) = Real.log Sc.N * (5 * Sc.N) := by grind
    calc Sc.Q = Sc.Q * 1 := (mul_one _).symm
      _ ≤ Sc.Q * (5 / Sc.Q * Real.log Sc.N * Sc.N) := mul_le_mul_of_nonneg_left h54 hQ0.le
      _ = Real.log Sc.N * (5 * Sc.N) := e
  by_cases hle : Sc.N ≤ 40
  · have h7 : (1 : ℝ) ≤ Sc.Q / (5 * Sc.N) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    exact h7.trans h6
  · have h8 : Real.exp 1 ≤ Sc.N := by
      have := Real.exp_one_lt_d9; linarith
    exact (Real.le_log_iff_exp_le hN0).mpr h8

/-- For layer scales, the log gain of the stage is at least `1`. -/
private theorem p51c_one_le_logGain {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout}
    {m : ℕ} {Sc : CascadeClasses.Scales} (hSc : IsLayerScales P N1 S m Sc) :
    1 ≤ logGain P N1 k m := by
  have hlog := p51c_one_le_log_N Sc
  rw [hSc.2.1] at hlog
  unfold logGain beta
  nlinarith

/-- From the facts of Lemma S with `0 < ε ≤ 1/4`, the coefficient control H2 (A) and the amplitude
law H3, the propagator bound H4 holds at stage `m`. -/
private theorem p51c_of_facts {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} (hS : ReadoutFacts W P ε N1 k S) {m : ℕ} (hm : 1 ≤ m) (hε0 : 0 < ε)
    (hε4 : ε ≤ 1 / 4) {cj : ℕ → ℝ} (hH2A : CascadeHypH2A P N1 k S m cj)
    (hH3 : CascadeHypH3Law P N1 k S m) : CascadeHypH4Prop W P ε N1 k S m := by
  intro Sc hSc A _ hAeq R hR t' ht' t ht htt'
  have hL : 1 ≤ logGain P N1 k m := p51c_one_le_logGain hSc
  obtain ⟨⟨-, htin, hTstar, -, -, hwt⟩, hN, -, -, -⟩ := hSc
  have hm1 : 1 ≤ m + 1 := Nat.le_add_left 1 m
  have hε1 : ε < 1 := by linarith
  set D : CascadeClasses.Frame := Sc.toFrame
  have hR' : CascadeClasses.PrePropagator D A R := hR
  have hAeq' : ∀ s ∈ D.I, A s = calA P N1 k S m s := hAeq
  have hDtin : D.tin = S.tIn m := htin
  have hDT : D.Tstar = S.Tstar := hTstar
  have hDI : D.I = S.Iwin m := by
    change Ico D.tin D.Tstar = Ico (S.tIn m) S.Tstar
    rw [hDtin, hDT]
  have hA : D.tin ≤ S.tA m := by rw [hDtin]; exact (hS.tIn_lt_tA hm).le
  have hAB : S.tA m ≤ S.tB m := ((hS.tA_lt_tOne hm).trans (hS.tOne_lt_tB hm)).le
  have hBA' : S.tB m ≤ S.tA (m + 1) := by
    rw [hS.tB_eq_tIn_succ hm]; exact (hS.tIn_lt_tA hm1).le
  have hA'T' : S.tA (m + 1) < S.Tstar :=
    ((hS.tA_lt_tOne hm1).trans (hS.tOne_lt_tB hm1)).trans (hS.tB_lt_Tstar hm1)
  have hA'T : S.tA (m + 1) < D.Tstar := by rw [hDT]; exact hA'T'
  have hGI : S.Gwin m ⊆ S.Iwin m := fun s hs ↦
    ⟨hs.1, hs.2.trans_lt ((hAB.trans hBA').trans_lt hA'T')⟩
  have hGeq : Icc D.tin (S.tA m) = S.Gwin m := by rw [hDtin]; rfl
  have hNpos : 0 < N P N1 m := by rw [← hN]; exact lt_trans one_pos Sc.one_lt_N
  have hσpos : 0 < S.sigma (m - 1) := hS.sigma_pos (m - 1)
  set lam : ℝ := N P N1 m / S.sigma (m - 1) with hlam
  have hlampos : 0 < lam := div_pos hNpos hσpos
  have hΓ : 0 < S.Gam P N1 k m := hS.Gam_pos hm
  have hLpos : 0 < logGain P N1 k m := one_pos.trans_le hL
  have hzeta : ∀ s ∈ S.Iwin m, ‖S.zeta m s‖ ≠ 0 := fun s hs ↦
    ((show (0 : ℝ) < 1 - ε by linarith).trans_le (hS.zeta_window_eps hm hs).1).ne'
  have haH : ∀ s ∈ S.Iwin m, aHat P N1 k S m s = lam * S.acoef P N1 k m s := fun s hs ↦
    p51c_aHat_eq_scale P N1 k S m s hNpos.ne' hσpos.ne' (hzeta s hs)
  have hbH : ∀ s, S.bhat m s = S.bcoef P N1 m s / lam := fun s ↦
    p51c_bhat_eq_scale P N1 S m s hNpos.ne' hσpos.ne'
  have hcdA : ContDiffOn ℝ ∞ (aHat P N1 k S m) (S.Iwin m) := hH2A.2.1.1
  have hcdB : ContDiffOn ℝ ∞ (S.bhat m) (S.Iwin m) := hH2A.2.2.1.1
  have hahc : ContinuousOn (aHat P N1 k S m) D.I := by rw [hDI]; exact hcdA.continuousOn
  have hbhc : ContinuousOn (S.bhat m) D.I := by rw [hDI]; exact hcdB.continuousOn
  have hA0 : ∀ s ∈ D.I, ∀ v : R2, (A s v) 0 = aHat P N1 k S m s * v 1 :=
    fun s hs v ↦ by rw [hAeq' s hs]; exact p51c_calA_apply0 P N1 k S m s v
  have hA1 : ∀ s ∈ D.I, ∀ v : R2, (A s v) 1 = S.bhat m s * v 0 :=
    fun s hs v ↦ by rw [hAeq' s hs]; exact p51c_calA_apply1 P N1 k S m s v
  have hy0 : ∀ s ∈ D.I, HasDerivWithinAt (S.Ytop P N1 m) (A s (S.Ytop P N1 m s)) D.I s := by
    intro s hs; rw [hAeq' s hs]; rw [hDI] at hs ⊢; exact hH3 s hs
  have hwt' : ∀ s ∈ D.I, D.wt s = ‖S.Ytop P N1 m s‖ / Sc.Ystar := fun s _ ↦ hwt s
  have hpos : ∀ s ∈ Icc D.tin (S.tA m), 0 < aHat P N1 k S m s ∧ 0 < S.bhat m s := by
    rw [hGeq]; intro s hs
    have hab := hS.growth_ab_pos hm hs
    refine ⟨?_, ?_⟩
    · rw [haH s (hGI hs)]; exact mul_pos hlampos hab.1
    · rw [hbH s]; exact div_pos hab.2 hlampos
  set a' : ℝ → ℝ := derivWithin (aHat P N1 k S m) (S.Iwin m)
  set b' : ℝ → ℝ := derivWithin (S.bhat m) (S.Iwin m)
  have hda : ∀ s ∈ Icc D.tin (S.tA m),
      HasDerivWithinAt (aHat P N1 k S m) (a' s) (Icc D.tin (S.tA m)) s := by
    rw [hGeq]; intro s hs
    exact ((hcdA.differentiableOn (by simp) s (hGI hs)).hasDerivWithinAt).mono hGI
  have hdb : ∀ s ∈ Icc D.tin (S.tA m),
      HasDerivWithinAt (S.bhat m) (b' s) (Icc D.tin (S.tA m)) s := by
    rw [hGeq]; intro s hs
    exact ((hcdB.differentiableOn (by simp) s (hGI hs)).hasDerivWithinAt).mono hGI
  have hUI : UniqueDiffOn ℝ (S.Iwin m) := uniqueDiffOn_Ico _ _
  have ha'c : ContinuousOn a' (Icc D.tin (S.tA m)) := by
    rw [hGeq]; exact (hcdA.continuousOn_derivWithin hUI (by simp)).mono hGI
  have hb'c : ContinuousOn b' (Icc D.tin (S.tA m)) := by
    rw [hGeq]; exact (hcdB.continuousOn_derivWithin hUI (by simp)).mono hGI
  have hUG : UniqueDiffOn ℝ (S.Gwin m) := uniqueDiffOn_Icc (hS.tIn_lt_tA hm)
  have hlog : ∀ s ∈ Icc D.tin (S.tA m),
      |a' s / aHat P N1 k S m s| + |b' s / S.bhat m s| ≤
        ε * S.Gam P N1 k m / logGain P N1 k m := by
    intro s hs'
    have hs : s ∈ S.Gwin m := by rwa [hGeq] at hs'
    obtain ⟨da, db, hda', hdb', hbd, -⟩ := ((hS.H4 m hm).1 s hs).2.2.2.2.2
    have hab := hS.growth_ab_pos hm hs
    have h1 : HasDerivWithinAt (aHat P N1 k S m) (lam * da) (S.Gwin m) s :=
      (hda'.const_mul lam).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem self_mem_nhdsWithin (fun u hu ↦ haH u (hGI hu)))
        (haH s (hGI hs))
    have h2 : HasDerivWithinAt (S.bhat m) (db / lam) (S.Gwin m) s :=
      (hdb'.div_const lam).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem self_mem_nhdsWithin (fun u _ ↦ hbH u)) (hbH s)
    have hda2 : HasDerivWithinAt (aHat P N1 k S m) (a' s) (S.Gwin m) s := by
      have := hda s hs'; rwa [hGeq] at this
    have hdb2 : HasDerivWithinAt (S.bhat m) (b' s) (S.Gwin m) s := by
      have := hdb s hs'; rwa [hGeq] at this
    have ea : a' s = lam * da := by
      rw [← hda2.derivWithin (hUG s hs), h1.derivWithin (hUG s hs)]
    have eb : b' s = db / lam := by
      rw [← hdb2.derivWithin (hUG s hs), h2.derivWithin (hUG s hs)]
    have qa : a' s / aHat P N1 k S m s = da / S.acoef P N1 k m s := by
      rw [ea, haH s (hGI hs), mul_div_mul_left _ _ hlampos.ne']
    have qb : b' s / S.bhat m s = db / S.bcoef P N1 m s := by
      rw [eb, hbH s]
      field_simp
    rw [qa, qb]
    exact hbd
  have hIg : (S.tA m - D.tin) * (ε * S.Gam P N1 k m / logGain P N1 k m) ≤ (1 + ε) * ε := by
    rw [hDtin]
    have h1 := hS.Ig_le hm
    have h2 : 0 ≤ ε * S.Gam P N1 k m / logGain P N1 k m := by positivity
    calc (S.tA m - S.tIn m) * (ε * S.Gam P N1 k m / logGain P N1 k m)
        ≤ ((1 + ε) * logGain P N1 k m / S.Gam P N1 k m) *
            (ε * S.Gam P N1 k m / logGain P N1 k m) := mul_le_mul_of_nonneg_right h1 h2
      _ = (1 + ε) * ε := by field_simp
  have hdom : ∀ s ∈ Icc D.tin (S.tA m),
      ε * S.Gam P N1 k m / logGain P N1 k m / 4 * (1 + ε ^ 2) ≤
        2 * Real.sqrt (aHat P N1 k S m s * S.bhat m s) * ε := by
    rw [hGeq]; intro s hs
    rw [haH s (hGI hs), hbH s,
      Construction.Cascade.PropagatorBound.sqrt_mul_rescale hlampos]
    have hγ : (1 - ε) * S.Gam P N1 k m ≤
        Real.sqrt (S.acoef P N1 k m s * S.bcoef P N1 m s) := (hS.gamma_window hm hs).1
    have hεΓ : 0 < ε * S.Gam P N1 k m := mul_pos hε0 hΓ
    have h3 : ε * S.Gam P N1 k m / logGain P N1 k m ≤ ε * S.Gam P N1 k m := by
      rw [div_le_iff₀ hLpos]
      nlinarith
    have hc : (1 + ε ^ 2) / 4 ≤ 2 * (1 - ε) := by nlinarith
    calc ε * S.Gam P N1 k m / logGain P N1 k m / 4 * (1 + ε ^ 2)
        = ε * S.Gam P N1 k m / logGain P N1 k m * ((1 + ε ^ 2) / 4) := by ring
      _ ≤ ε * S.Gam P N1 k m * (2 * (1 - ε)) :=
          mul_le_mul h3 hc (by positivity) hεΓ.le
      _ = 2 * ((1 - ε) * S.Gam P N1 k m) * ε := by ring
      _ ≤ 2 * Real.sqrt (S.acoef P N1 k m s * S.bcoef P N1 m s) * ε :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hγ two_pos.le) hε0.le
  have hrw : ∀ s ∈ Icc D.tin (S.tA m),
      1 - ε ≤ |aHat P N1 k S m s| / Real.sqrt (aHat P N1 k S m s * S.bhat m s) ∧
        |aHat P N1 k S m s| / Real.sqrt (aHat P N1 k S m s * S.bhat m s) ≤ 1 + ε := by
    rw [hGeq]; intro s hs
    have hab := hS.growth_ab_pos hm hs
    rw [haH s (hGI hs), hbH s,
      Construction.Cascade.PropagatorBound.ratio_rescale hab.1 hab.2 hlampos]
    exact hS.eigen_ratio_window_t hm hs
  have hinit : (S.Ytop P N1 m D.tin) 0 =
      |aHat P N1 k S m D.tin| / Real.sqrt (aHat P N1 k S m D.tin * S.bhat m D.tin) *
        (S.Ytop P N1 m D.tin) 1 := by
    rw [hDtin]
    have h0 : S.tIn m ∈ S.Gwin m := ⟨le_rfl, (hS.tIn_lt_tA hm).le⟩
    have hab := hS.growth_ab_pos hm h0
    rw [haH _ (hGI h0), hbH _, p51c_Ytop_apply0, p51c_Ytop_apply1,
      Construction.Cascade.PropagatorBound.ratio_rescale hab.1 hab.2 hlampos,
      SkeletonReadout.OmegaHat, hS.eigen_datum hm]
    have hq : Real.sqrt (S.bcoef P N1 m (S.tIn m) / S.acoef P N1 k m (S.tIn m)) ≠ 0 :=
      (Real.sqrt_pos.mpr (div_pos hab.2 hab.1)).ne'
    have hσ0 : S.sigma (m - 1) ≠ 0 := hσpos.ne'
    have hN0 : N P N1 m ≠ 0 := hNpos.ne'
    rw [hlam]
    field_simp
  have hIcc : ∀ {a b : ℝ}, a ≤ b → S.tIn m ≤ a → b < S.Tstar →
      EqOn (fun s ↦ |aHat P N1 k S m s| + |S.bhat m s|)
        (fun s ↦ |S.ahat P N1 k m s| + |S.bhat m s|) (uIcc a b) := by
    intro a b hab ha hb s hs
    rw [uIcc_of_le hab] at hs
    have hs' : s ∈ S.Iwin m := ⟨ha.trans hs.1, hs.2.trans_lt hb⟩
    simp only [p51c_aHat_eq_ahat hS hm hε1 hs']
  have hIccA : ∀ {a b : ℝ}, a ≤ b → S.tIn m ≤ a → b < S.Tstar →
      EqOn (fun s ↦ |aHat P N1 k S m s|) (fun s ↦ |S.ahat P N1 k m s|) (uIcc a b) := by
    intro a b hab ha hb s hs
    rw [uIcc_of_le hab] at hs
    have hs' : s ∈ S.Iwin m := ⟨ha.trans hs.1, hs.2.trans_lt hb⟩
    simp only [p51c_aHat_eq_ahat hS hm hε1 hs']
  have htA : S.tIn m ≤ S.tA m := (hS.tIn_lt_tA hm).le
  have htB : S.tB m < S.Tstar := hS.tB_lt_Tstar hm
  have hst : ∫ s in S.tA m..S.tB m, (|aHat P N1 k S m s| + |S.bhat m s|) ≤ W.Cst := by
    rw [intervalIntegral.integral_congr (hIcc hAB htA htB),
      Construction.Cascade.PropagatorBound.intervalIntegral_eq_integral_Icc hAB]
    exact hS.steer_le_Cst hm
  have hb0 : ∀ s ∈ Icc (S.tB m) (S.tA (m + 1)), S.bhat m s = 0 :=
    fun s hs ↦ (hS.hold_facts hm hs).2.2
  have hy01 : ∀ s ∈ Icc (S.tB m) (S.tA (m + 1)), (S.Ytop P N1 m s) 1 = 0 := by
    intro s hs
    rw [p51c_Ytop_apply1, SkeletonReadout.OmegaHat, (hS.hold_facts hm hs).2.1, mul_zero, zero_div]
  have hCh : ∫ s in S.tB m..S.tA (m + 1), |aHat P N1 k S m s| ≤ W.Ch := by
    rw [intervalIntegral.integral_congr (hIccA hBA' (htA.trans hAB) hA'T'),
      Construction.Cascade.PropagatorBound.intervalIntegral_eq_integral_Icc hBA']
    exact hS.hold_le_Ch hm
  have htl : ∀ b, S.tA (m + 1) ≤ b → b < D.Tstar →
      ∫ s in S.tA (m + 1)..b, (|aHat P N1 k S m s| + |S.bhat m s|) ≤ W.Ctl := by
    intro b hb hbT
    rw [hDT] at hbT
    rw [intervalIntegral.integral_congr (hIcc hb ((htA.trans hAB).trans hBA') hbT)]
    refine (Construction.Cascade.PropagatorBound.intervalIntegral_le_integral_Ico hb hbT
      (hS.tail_integrable hm) (fun s _ ↦ by positivity)).trans (hS.tail_le_Ctl hm)
  have key := Construction.Cascade.PropagatorBound.norm_le_of_entries hR' hA hAB hBA' hA'T
    hahc hbhc hA0 hA1 (S.Ytop P N1 m) hy0 Sc.Ystar_pos hwt' hε1 hpos hda hdb ha'c hb'c
    hlog hIg hε0.le le_rfl hdom hrw hinit hst hb0 hy01 hCh htl t' ht' t ht htt'
  unfold CRdef
  exact key

end PropagatorBoundStatement

/-- Proposition 5.1 (c). Under the standing hypotheses and the propagator hypotheses of stage
`m ≥ 1` with log gain at least `1`, every pre-propagator of the amplitude system is bounded by
`CRdef W ε wt(t) / wt(t')`. -/
theorem PropagatorBoundStatement.proof : PropagatorBoundStatement := by
  intro W Lc A C P B ε N1 k S hStd _ m hm _ cj CRc K Kmaster hhyp
  exact Cascade.PropagatorBoundStatement.p51c_of_facts hStd.skel.facts hm hStd.skel.eps_pos
    ((hStd.skel.eps_le.trans (min_le_left _ _)).trans (min_le_left _ _))
    hhyp.2.2.1.2.2.2.2.2.2 hhyp.2.2.2.1.1

end AffineCore.Cascade
