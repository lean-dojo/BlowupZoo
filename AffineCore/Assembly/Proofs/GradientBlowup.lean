/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Framework.ODE.Stage1Basics
import AffineCore.Skeleton.Framework.ReadoutDict
import AffineCore.Skeleton.Framework.StageAux.ReadoutAlong
import Mathlib.Analysis.Real.Pi.Bounds

import AffineCore.Gauge.Proofs.TimeRegularity.AngleGapSizes
public import AffineCore.Assembly.Proofs.VorticityBlowup
import CAS.CEGA

/-!
# Theorem 7.6 (b): the temperature gradient blows up

After the target time of stage `n` the temperature gradient of an assembled solution at the origin
is at least `(1 - ε²) c_A N_n^β`, so the gradient exceeds every bound near `T*`
(`GradientBlowupStatement.proof`). The gradient at the origin is `Gbelow` (Proposition 7.3), whose
component along `-ê_n` is the sum `∑_j ρ_j A_j cos(tilt_j - tilt_n)` and is at least the amplitude
`A_n` of stage `n` (`floor`). No layer cancels another: the ramps and amplitudes are nonnegative,
and Lemma S (e) keeps each `tilt_j` within a right angle of `tilt_n`, so every term of the sum is
nonnegative. The sum is then at least its term `j = n`, which is `A_n` once the ramp of stage `n`
is `1`.
-/

public section

noncomputable section
open Set MeasureTheory Filter Topology

namespace AffineCore

open BoussinesqBlowup StageAnalysis

namespace Assembly

namespace GradientBlowupStatement

/-- The component of `-Gbelow` along `ê_n` is `∑_{j < m} ρ_j A_j cos(tilt_j - tilt_n)`. -/
theorem neg_inner_Gbelow_ehat (S : SkeletonReadout) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (m n : ℕ) (t : ℝ) :
    -inner ℝ (S.Gbelow P N1 k m t) (S.ehat n t) =
      ∑ j ∈ Finset.range m,
        S.ramp P N1 k j t * S.Aamp P N1 j t * Real.cos (S.tilt j t - S.tilt n t) := by
  unfold SkeletonReadout.Gbelow
  rw [inner_neg_left, neg_neg, sum_inner]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [real_inner_smul_left, AffineCore.SkeletonReadout.ehat_eq_unitAt_tilt,
      AffineCore.SkeletonReadout.ehat_eq_unitAt_tilt,
      Skeleton.StageAux.ReadoutAlong.inner_unitAt_unitAt_eq_cos]

/-- Under Lemma S (b), (d) and H4 with `ε < 1`, every frequency `N_m` is positive. -/
theorem N_pos (W : StageWindows) (P : DesignParams) (ε : ℝ) (N1 : ℝ) (k : ℕ → ℕ)
    (S : SkeletonReadout) (hε1 : ε < 1) (hb : StageAnalysis.Timeline W P ε N1 k S)
    (hd : StageAnalysis.VorticityScaleBounds W P ε N1 S)
    (hH4 : StageAnalysis.CoefficientBounds W P ε N1 k S) :
    ∀ m : ℕ, 1 ≤ m → 0 < N P N1 m := by
  intro m hm
  obtain ⟨-, -, hstage, -⟩ := hb
  obtain ⟨-, -, -, -, -, hpos⟩ := hd
  have ht : S.tIn m ∈ S.Gwin m := ⟨le_rfl, (hstage m hm).1.le⟩
  obtain ⟨ha, hbb, -, -, hmem, -⟩ := (hH4 m hm).1 (S.tIn m) ht
  have hlo : 1 - ε ≤ (N P N1 m / S.sigma (m - 1)) /
      Real.sqrt (S.bcoef P N1 m (S.tIn m) / S.acoef P N1 k m (S.tIn m)) := hmem.1
  have hsq : 0 < Real.sqrt (S.bcoef P N1 m (S.tIn m) / S.acoef P N1 k m (S.tIn m)) :=
    Real.sqrt_pos.2 (div_pos hbb ha)
  have h2 : 0 < N P N1 m / S.sigma (m - 1) :=
    (div_pos_iff_of_pos_right hsq).1 (by linarith)
  exact (div_pos_iff_of_pos_right (hpos _)).1 h2

/-- After the target time `t_A(n)` and before `T*`, the time lies in `[t_in(m), t_in(m + 1))` for
some stage `m ≥ n`. -/
private theorem stage (W : StageWindows) (P : DesignParams) (ε : ℝ)
    (N1 : ℝ) (k : ℕ → ℕ)
    (S : SkeletonReadout) (hb : StageAnalysis.Timeline W P ε N1 k S) (n : ℕ) (hn : 1 ≤ n) (t : ℝ)
    (ht1 : S.tA n ≤ t) (ht2 : t < S.Tstar) :
    ∃ m : ℕ, n ≤ m ∧ S.tIn m ≤ t ∧ t < S.tIn (m + 1) := by
  classical
  obtain ⟨-, -, hstage, -, hlim, -⟩ := hb
  have hev : ∀ᶠ i in atTop, t < S.tIn i := hlim.eventually (lt_mem_nhds ht2)
  obtain ⟨J, hJ⟩ := eventually_atTop.1 hev
  have hex : ∃ j : ℕ, t < S.tIn (n + j + 1) := ⟨J, hJ _ (by omega)⟩
  refine ⟨n + Nat.find hex, Nat.le_add_right _ _, ?_, Nat.find_spec hex⟩
  cases hfind : Nat.find hex with
  | zero =>
    rw [add_zero]
    exact (hstage n hn).1.le.trans ht1
  | succ j =>
    have hj : j < Nat.find hex := by rw [hfind]; exact Nat.lt_succ_self j
    have h := Nat.find_min hex hj
    rw [not_lt, add_assoc] at h
    exact h

/-- Under Lemma S (b), (c), (e) with `ε ≤ 1/2`, after `t_A(n)` the amplitude `A_n` is at most the
component of `-Gbelow` along `ê_n`. -/
private theorem floor (W : StageWindows) (P : DesignParams) (ε : ℝ)
    (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (hP : P.Admissible) (hεle : ε ≤ 1 / 2)
    (hb : StageAnalysis.Timeline W P ε N1 k S)
    (hc : StageAnalysis.CovectorAmplitudeBounds W P ε N1 k S)
    (he : StageAnalysis.AngleBounds W P ε N1 k S) (hNpos : ∀ j : ℕ, 1 ≤ j → 0 < N P N1 j) (n m : ℕ)
    (hn : 1 ≤ n) (hnm : n ≤ m) (t : ℝ) (ht1 : S.tA n ≤ t) (htm : S.tIn m ≤ t) (ht2 : t < S.Tstar) :
    S.Aamp P N1 n t ≤ -inner ℝ (S.Gbelow P N1 k (m + 1) t) (S.ehat n t) := by
  rw [neg_inner_Gbelow_ehat]
  have hmono := AffineCore.TimeRegularity.SizesZ1Closed.tIn_mono W P ε N1 k S hb
  obtain ⟨-, -, hpair, h0l, -⟩ := he
  have hI : ∀ j : ℕ, 1 ≤ j → j ≤ m → t ∈ S.Iwin j := fun j hj hjm ↦
    ⟨(hmono j m hj hjm).trans htm, ht2⟩
  have hIn : t ∈ S.Iwin n := hI n hn hnm
  have hn0 : n ≠ 0 := by omega
  have hrampn : S.ramp P N1 k n t = 1 :=
    ((hc n hn).2 t hIn).2.2.2.2.2.2.2.2.2.2.2.2.1 ((hc n hn).1.trans ht1)
  have hterm : ∀ j ∈ Finset.range (m + 1),
      0 ≤ S.ramp P N1 k j t * S.Aamp P N1 j t * Real.cos (S.tilt j t - S.tilt n t) := by
    intro j hj
    have hjm : j ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    refine mul_nonneg (mul_nonneg (Skeleton.ReadoutDict.ramp_nonneg S P N1 k hP j t) ?_) ?_
    · rcases Nat.eq_zero_or_pos j with hj0 | hj1
      · subst hj0
        simp only [SkeletonReadout.Aamp, ite_true]
        linarith [hP.one_le_A0]
      · have hTh : S.Theta j t < 0 := ((hc j hj1).2 t (hI j hj1 hjm)).2.2.2.2.2.2.2.2.2.1
        have hj0 : j ≠ 0 := by omega
        simp only [SkeletonReadout.Aamp, SkeletonReadout.Pamp, hj0, ite_false]
        exact mul_nonneg (mul_nonneg (hNpos j hj1).le
          (norm_nonneg _)) (by linarith)
    · apply Real.cos_nonneg_of_mem_Icc
      rcases Nat.eq_zero_or_pos j with hj0 | hj1
      · subst hj0
        have h := h0l n hn t hIn
        have hrw : S.tilt 0 t - S.tilt n t = -S.thetaPair 0 n t := by
          unfold SkeletonReadout.thetaPair; ring
        rw [hrw]
        have hs1 := hP.sStar_lt_one
        have hs0 := hP.sStar_pos
        constructor <;> nlinarith [h.1, h.2, Real.pi_gt_three]
      · have h := hpair j n hj1 hn t (hI j hj1 hjm) hIn
        have hj0 : j ≠ 0 := by omega
        have hrw : S.tilt j t - S.tilt n t = S.phi j t - S.phi n t := by
          simp only [SkeletonReadout.tilt, hj0, hn0, ite_false]
        rw [hrw]
        obtain ⟨h1, h2⟩ := abs_le.1 h
        constructor <;> linarith [Real.pi_gt_three]
  calc S.Aamp P N1 n t
      = S.ramp P N1 k n t * S.Aamp P N1 n t * Real.cos (S.tilt n t - S.tilt n t) := by cas
    _ ≤ ∑ j ∈ Finset.range (m + 1),
          S.ramp P N1 k j t * S.Aamp P N1 j t * Real.cos (S.tilt j t - S.tilt n t) :=
        Finset.single_le_sum hterm (Finset.mem_range.2 (Nat.lt_succ_of_le hnm))

/-- If `∇g(0) = G` and `v` is a unit vector, then `-⟪G, v⟫ ≤ |∇g(0)|`. -/
theorem neg_inner_le_gradSize (g : R2 → ℝ) (G v : R2) (hv : ‖v‖ = 1)
    (hread : ∀ w : R2, fderiv ℝ g 0 w = inner ℝ G w) : -inner ℝ G v ≤ gradSize g 0 := by
  unfold gradSize
  have h := (fderiv ℝ g 0).le_opNorm v
  rw [hv, mul_one, hread v, Real.norm_eq_abs] at h
  exact (neg_le_abs _).trans h

/-- Part (b) for any temperature whose gradient at the origin is read off as `Gbelow` on each
interval `[t_in(m), t_in(m + 1))`. -/
private theorem core (W : StageWindows) (P : DesignParams) (ε : ℝ)
    (N1 : ℝ) (k : ℕ → ℕ)
    (S : SkeletonReadout) (hW : W.Valid) (hP : P.Admissible) (hε : 0 < ε) (hεle : ε ≤ 1 / 2)
    (hS : StageAnalysis.ReadoutFacts W P ε N1 k S) (θ : ℝ → R2 → ℝ)
    (hread : ∀ m : ℕ, 1 ≤ m → ∀ t ∈ Ico (S.tIn m) (S.tIn (m + 1)), t < S.Tstar →
      DifferentiableAt ℝ (θ t) 0 ∧
        ∀ v : R2, fderiv ℝ (θ t) 0 v = inner ℝ (S.Gbelow P N1 k (m + 1) t) v) :
    GradientBlowup W P ε N1 S θ := by
  have hNpos := N_pos W P ε N1 k S (by linarith) hS.b hS.d hS.H4
  have key : ∀ n : ℕ, 1 ≤ n → ∀ t : ℝ, S.tA n ≤ t → t < S.Tstar →
      DifferentiableAt ℝ (θ t) 0 ∧ S.Aamp P N1 n t ≤ gradSize (θ t) 0 := by
    intro n hn t ht1 ht2
    obtain ⟨m, hnm, htm, htm1⟩ := stage W P ε N1 k S hS.b n hn t ht1 ht2
    obtain ⟨hdiff, hfd⟩ := hread m (hn.trans hnm) t ⟨htm, htm1⟩ ht2
    refine ⟨hdiff, (floor W P ε N1 k S hP hεle hS.b hS.c hS.e hNpos n m hn hnm t
      ht1 htm ht2).trans ?_⟩
    exact neg_inner_le_gradSize (θ t) _ _
      (by rw [AffineCore.SkeletonReadout.ehat_eq_unitAt_tilt];
           exact Skeleton.StageAux.Stage1Basics.norm_unitAt _) hfd
  refine ⟨fun n hn t ht ↦ ?_, fun M ↦ ?_⟩
  · obtain ⟨hdiff, hge⟩ := key n hn t ht.1 ht.2
    refine ⟨hdiff, le_trans ?_ hge⟩
    have hIn : t ∈ S.Iwin n := ⟨(hS.b.2.2.1 n hn).1.le.trans ht.1, ht.2⟩
    have hA := (((hS.c n hn).2 t hIn).2.2.2.2.2.2.2.2.2.2.2.2.2).1 ht.1
    have hnn : 0 ≤ W.cA * N P N1 n ^ beta :=
      mul_nonneg hW.cA_pos.le
        (Real.rpow_nonneg (hNpos n hn).le _)
    nlinarith [hA.1, sq_nonneg ε]
  · have hσ := Assembly.VorticityBlowupStatement.sigma_tendsto_atTop W P ε N1 S hε hεle hS.d
    have hσ1 : Tendsto (fun n : ℕ ↦ S.sigma (n + 1)) atTop atTop :=
      hσ.comp (tendsto_add_atTop_nat 1)
    have hgrow : Tendsto (fun n : ℕ ↦ (1 - ε) * (S.sigma (n + 1) * S.sigma (n + 1))) atTop atTop :=
      (hσ1.atTop_mul_atTop₀ hσ1).const_mul_atTop (by linarith)
    obtain ⟨n, hn⟩ := eventually_atTop.1 (hgrow.eventually_ge_atTop M)
    obtain ⟨-, -, hstage, -⟩ := hS.b
    obtain ⟨-, -, -, hclock, -⟩ := hS.d
    have hT : S.tB (n + 1) < S.Tstar := (hstage (n + 1) (by omega)).2.2.2.2.1
    filter_upwards [Ico_mem_nhdsLT hT] with t ht
    refine ⟨0, ?_⟩
    have htA : S.tA (n + 1) ≤ t := by grind
    obtain ⟨-, hge⟩ := key (n + 1) (by omega) t htA ht.2
    have hA := ((hclock (n + 1) (by omega)).2.2.2.2.1 t ht).1
    change M ≤ gradSize (θ t) 0
    calc M ≤ (1 - ε) * (S.sigma (n + 1) * S.sigma (n + 1)) := hn n le_rfl
      _ = (1 - ε) * S.sigma (n + 1) ^ 2 := by ring
      _ ≤ gradSize (θ t) 0 := hA.trans hge

end GradientBlowupStatement

/-- Theorem 7.6 (b), from Proposition 7.3, for every assembled solution on a readout in full
standing. -/
theorem GradientBlowupStatement.proof (h : AssembledDataClassStatement) :
    GradientBlowupStatement := by
  intro W A C P B ε N1 k S hStd θ p fθ u fu hassembled
  have hs := hStd.budg.skel
  have hS : ReadoutFacts W P ε N1 k S := hs.facts
  have hεh : ε ≤ 1 / 2 :=
    ((hs.eps_le.trans (min_le_left _ _)).trans (min_le_left _ _)).trans (by norm_num)
  refine Assembly.GradientBlowupStatement.core W P ε N1 k S hs.valid hs.admissible hs.eps_pos
    hεh hS θ fun m hm t ht htT ↦ ?_
  obtain ⟨-, -, -, -, -, -, h7, -⟩ := h W A C P B ε N1 k S hStd θ p fθ u fu hassembled
  have hr := (h7 m hm t (Ico_subset_Icc_self ht) htT).1
  exact ⟨hr.differentiableAt, fun v ↦ by rw [hr.fderiv, innerSL_apply_apply]⟩

end Assembly

end AffineCore
