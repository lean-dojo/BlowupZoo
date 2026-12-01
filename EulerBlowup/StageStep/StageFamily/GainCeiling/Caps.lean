/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.TowerEstimates.OlderLayers.Rates.ScheduleSizes
import EulerBlowup.StageStep.NextStage.CentreRows

import EulerBlowup.Evolution.LocalStep
import EulerBlowup.StageStep.NextStage.NodeBackgrounds
public import EulerBlowup.StageStep.NextStage.Stretching
import EulerBlowup.StageStep.GrowthTailRing.SelectedMember
import EulerBlowup.StageStep.GainPair
import CAS.CEGA
import BoussinesqBlowup.StageStep.WindowKit
import EulerBlowup.StageStep.StepRecordsR.KinRecords
import EulerBlowup.StageStep.StepRecordsR.PhaseBox.Basic
import EulerBlowup.StageStep.NextStage.RecipeRow.Antecedents
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Data.NNRat.Floor
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Data.Rat.Cast.OfScientific
import Mathlib.Geometry.Euclidean.Volume.Basic
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.Height.Projectivization
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Monotonicity.Lemmas
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Presheaf

/-!
# The gain ceiling of a stage and the amplitude caps

We define the ceiling `TowerData.LamHi` of stage `k` and prove that the gain of the child stays
below `exp (LamHi - 9)` along a run (`growth_abs_le_exp_LamHi_of_kin`, `gain_le_LamHi`), using that
the background gradient of layer `k + 1` stays at most `2.3 A_flat`. This gives the caps of the
amplitude window along the run (`ampwin_capAll_along`). A run inside the horizon lasts at most 2
(`hfam_of_Lr_aux_len2`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff

namespace EulerBlowup.Ring
open BoussinesqBlowup
namespace Tower

open BoussinesqBlowup.Layer

section Gain21
variable {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}

/-- Gain ceiling of stage `k`: `2 σ_flat (8 / (steerSched (κ_c A_flat)^(-1/3)) + 4) + 10`. -/
@[expose] def TowerData.LamHi (T : TowerData g κc Pr) (k : ℕ) : ℝ :=
  2 * T.pl.sigmaFlat k * (8 /
    (T.pl.steerSched (k + 1) * (κc * T.pl.Aflat k) ^ (-(1 / 3 : ℝ))) + 4) + 10

/-- Along the run the background gradient of layer `k + 1` stays at most `2.3 A_flat`, and at `t_k`
it is `A_flat` up to a relative `3·10⁻⁸` below and `1.2·10⁻⁷` above. -/
private theorem ampwin_capAll_along_aux_Glt (K : KOp) (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ) (NStar Cr Cd Cn Cε En Nrow : ℝ → ℝ)
    (Kc : ThrConsts) (b : RingBaseParams g)
    (T : TowerData g κc Pr) (k : ℕ) (βnext Λnext aPrev' : ℝ)
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (c : Tower.ControlMember Tower.flatScheme) (T' : TowerData g κc Pr) (s : ℝ)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c βnext Λnext aPrev' s)
    (hSC : ∀ s' ∈ Icc (T.pl.t k) s, Tower.StageCond T.pl T'.pl k s')
    (hSJ : ∀ s' ∈ Icc (T.pl.t k) s, StageJets Cε T' k s') :
    ∀ t ∈ Icc (T.pl.t k) s, ‖T'.pl.Glt (k + 1) t‖ ≤ 2.3 * T.pl.Aflat k ∧
      (t = T.pl.t k → (1 - 3e-8) * T.pl.Aflat k ≤ ‖T'.pl.Glt (k + 1) t‖ ∧ ‖T'.pl.Glt (k + 1) t‖ ≤
        (1 + 1.2e-7) * T.pl.Aflat k) := by
  intro t ht
  have hk : 1 ≤ k := hD.hk
  have hκ : 0 < κc := hD.kpos
  have hSR := hD.state.1
  have hA := hrun.1
  have hSC := hSC t ht
  have hSJ := hSJ t ht
  have hlayT : ∀ i, i ≤ k → T'.pl.t i = T.pl.t i ∧ T'.pl.P i = T.pl.P i :=
    fun i hi ↦ ⟨(hA.pl.times i hi).1, (hA.pl.params i hi).1⟩
  have hti : ∀ i j, i ≤ j → j ≤ k → T.pl.t i ≤ T.pl.t j := fun i j hij hj ↦
    hSR.t_mono.monotoneOn (show i ≤ k by omega) (show j ≤ k from hj) hij
  have hApos := hSR.Aflat_pos
  have hAk := hApos k le_rfl
  have hagree := Tower.WindowKit.child_sweep_band_aux_agree T.pl T'.pl k hA.pl hSR.t_mono
  have hAf' : ∀ i, i ≤ k → T'.pl.Aflat i = T.pl.Aflat i := fun i hi ↦ (hagree i hi).2.2.1
  obtain ⟨hAc, hσmono, -⟩ := TowerEstimates.TowerData.aflat_chain T.pl k hSR.toStateCore
  have hAmono : ∀ i, i < k + 1 → T.pl.Aflat i ≤ T.pl.Aflat k := fun i hi ↦ by
    have h := hAc i k (by omega) le_rfl
    nlinarith [one_le_pow₀ (show (1 : ℝ) ≤ 1e10 by norm_num) (n := k - i), hApos i (by omega)]
  have ht'le : ∀ i, i ≤ k → T'.pl.t i ≤ t := fun i hi ↦ by
    rw [(hlayT i hi).1]; exact (hti i k hi le_rfl).trans ht.1
  have htIn'le : ∀ i, i ≤ k + 1 → T'.pl.tIn i ≤ t := fun i hi ↦ by
    change T'.pl.t (i - 1) ≤ t
    rw [(hlayT (i - 1) (by omega)).1]
    exact (hti (i - 1) k (by omega) le_rfl).trans ht.1
  have hApast : ∀ i, i < k + 1 → T'.pl.Agrad i t ≤ Real.exp 0.123 * T.pl.Aflat i := by
    intro i hi
    have hAfi : 0 < T'.pl.Aflat i := by rw [hAf' i (by omega)]; exact hApos i (by omega)
    rcases Nat.lt_or_ge i k with hik | hik
    · have hmem : t ∈ Icc (T'.pl.tIn i) t := ⟨htIn'le i (by omega), le_rfl⟩
      have hg : T'.pl.t i ≤ t := ht'le i hik.le
      have h2 : T'.pl.Agrad i t / T'.pl.Aflat i ≤ Real.exp 0.123 := by
        rcases Nat.lt_or_ge (i + 1) k with hi2 | hi1
        · exact ((hSC.1 i hi2).grad t hmem hg).2
        · exact ((hSC.2.1 i (by omega)).grad t hmem hg).2
      rw [div_le_iff₀ hAfi, hAf' i (by omega)] at h2; exact h2
    · have hik' : i = k := by omega
      subst hik'
      have h2 := (hSC.2.2.2.2.1 t ⟨ht.1, le_rfl⟩).2
      rw [div_le_iff₀ hAfi, hAf' i le_rfl] at h2; exact h2
  have he : Real.exp 0.123 ≤ 1.1310 := by cega
  have hΛ : ∀ i < k + 1, T'.pl.Agrad i t ≤ Real.exp 0.123 * T.pl.Aflat k := fun i hi ↦
    (hApast i hi).trans (mul_le_mul_of_nonneg_left (hAmono i hi) (Real.exp_pos _).le)
  have hj : ∀ i < k + 1, SiteJetBoundsRing T' (T'.epsJRing Cε) i t := fun i hi ↦ hSJ i (by omega)
  have hepsEq : ∀ i, i < k + 1 → T'.epsJRing Cε i = T.epsJRing Cε i := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with h0 | h1
    · subst h0
      have hP1 : T'.pl.P 1 = T.pl.P 1 := (hlayT 1 hk).2
      unfold TowerData.epsJRing TowerData.betaL TowerData.gaugeL Tower.TowerData.N
      simp only [ite_true, hP1]
      rfl
    · have hPi : T'.pl.P i = T.pl.P i := (hlayT i (by omega)).2
      unfold TowerData.epsJRing TowerData.gaugeL Tower.TowerData.N
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), hPi]
  have heps : ∀ i < k + 1, 0 ≤ T'.epsJRing Cε i ∧ T'.epsJRing Cε i ≤ 1e-8 := by
    intro i hi
    rw [hepsEq i hi]
    rcases Nat.eq_zero_or_pos i with h0 | h1
    · subst h0; exact ⟨hD.eps0.1, hD.eps0.2.1.trans (by norm_num)⟩
    · rw [K0i_epsJRing_succ T Cε i h1]
      refine ⟨(hD.abs10.1 i (by omega)).1, (hD.abs10.2 i (by omega)).trans ?_⟩
      have : (2 : ℝ) ^ (-((i : ℝ) + 1)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by
        linarith)
      linarith [mul_le_mul_of_nonneg_left this (by norm_num : (0 : ℝ) ≤ 1e-8)]
  have hσ' : ∀ i' < k + 1, T'.pl.sigmaFlat i' ≤ T'.pl.sigmaFlat (k + 1 - 1) := by grind
  have herr0 :=
    (K13_siteErr_le_ring T' (T'.epsJRing Cε) (k + 1) t (Real.exp 0.123 * T.pl.Aflat k) hj
        (fun i hi ↦ (heps i hi).1)
    hσ' hΛ).2
  have hUp : TowerEstimates.epsUpTo (T'.epsJRing Cε) (k + 1) ≤ 1e-10 + 1e-8 := by
    obtain ⟨hε00, -, hsumP⟩ := Tower.abs10UpTo_of_sched T.pl Cε (k + 1) hD.abs10
    unfold TowerEstimates.epsUpTo
    rw [Finset.sum_range_succ']
    have h1 : ∑ i ∈ Finset.range k, T'.epsJRing Cε (i + 1) / 1.84 =
        (∑ j ∈ Finset.range (k + 1), T.pl.epsJ Cε j) / 1.84 := by
      rw [Finset.sum_range_succ' (fun j ↦ T.pl.epsJ Cε j), hε00, add_zero, Finset.sum_div]
      exact Finset.sum_congr rfl fun i hi ↦ by
        rw [hepsEq (i + 1) (by have := Finset.mem_range.1 hi; omega),
            K0i_epsJRing_succ T Cε (i + 1) (by omega)]
    rw [h1, hepsEq 0 (by omega)]
    have h0 : T.epsJRing Cε 0 / 1.84 ≤ 1e-10 := by
      have := hD.eps0.2.1; have := hD.eps0.1
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 1.84)]; linarith
    linarith
  have hUp0 : 0 ≤ TowerEstimates.epsUpTo (T'.epsJRing Cε) (k + 1) := by
    unfold TowerEstimates.epsUpTo
    exact Finset.sum_nonneg fun i hi ↦ div_nonneg (heps i (Finset.mem_range.1 hi)).1 (by norm_num)
  have herr : ‖T'.pl.Glt (k + 1) t - TowerEstimates.TowerData.GM T'.pl (k + 1) t‖ ≤
      2.3e-8 * T.pl.Aflat k := by
    refine herr0.trans ?_
    have h1 : 1.84 * TowerEstimates.epsUpTo (T'.epsJRing Cε) (k + 1) *
        (Real.exp 0.123 * T.pl.Aflat k) ≤
        1.84 * (1e-10 + 1e-8) * (1.1310 * T.pl.Aflat k) :=
      mul_le_mul (by nlinarith) (mul_le_mul_of_nonneg_right he hAk.le) (by positivity) (by norm_num)
    nlinarith
  have hnormA : ∀ i, ‖T'.pl.Theta i t • T'.pl.xi i t‖ = T'.pl.Agrad i t := fun i ↦ by
    unfold Tower.TowerData.Agrad; rw [norm_smul, Real.norm_eq_abs]
  have hGMdef : TowerEstimates.TowerData.GM T'.pl (k + 1) t = ∑ i ∈ Finset.range (k + 1),
      T'.pl.Theta i t • T'.pl.xi i t := rfl
  have hGMle : ‖TowerEstimates.TowerData.GM T'.pl (k + 1) t‖ ≤ ∑ i ∈ Finset.range (k + 1),
      T'.pl.Agrad i t := by
    rw [hGMdef]; refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun i _ ↦ hnormA i))
  have hsumA : ∑ i ∈ Finset.range (k + 1), T'.pl.Agrad i t ≤
      2 * (Real.exp 0.123 * T.pl.Aflat k) := by
    have holder : ∑ i ∈ Finset.range k, T'.pl.Agrad i t ≤ Real.exp 0.123 * T.pl.Aflat k := by
      rcases Nat.lt_or_ge k 2 with hk2 | _
      · have hk1 : k = 1 := by omega
        subst hk1
        rw [Finset.sum_range_one]; exact hΛ 0 (by omega)
      · calc ∑ i ∈ Finset.range k, T'.pl.Agrad i t ≤ ∑ i ∈ Finset.range k,
              Real.exp 0.123 * T.pl.Aflat i :=
              Finset.sum_le_sum fun i hi ↦ hApast i (by have := Finset.mem_range.1 hi; omega)
          _ = Real.exp 0.123 * ∑ i ∈ Finset.range k, T.pl.Aflat i := by rw [Finset.mul_sum]
          _ ≤ Real.exp 0.123 * T.pl.Aflat k := by
              refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
              have hterm : ∀ i ∈ Finset.range k, T.pl.Aflat i ≤
                  (1e10 : ℝ)⁻¹ ^ (k - i) * T.pl.Aflat k := by
                intro i hi
                have hi' := Finset.mem_range.1 hi
                have h := hAc i k (by omega) le_rfl
                have hp : 0 < (1e10 : ℝ) ^ (k - i) := by positivity
                rw [inv_pow, ← div_eq_inv_mul, le_div_iff₀ hp]; linarith
              refine (Finset.sum_le_sum hterm).trans ?_
              rw [← Finset.sum_mul]
              have hgeo : ∑ i ∈ Finset.range k, ((1e10 : ℝ)⁻¹) ^ (k - i) ≤ 1 := by
                have hre : ∑ i ∈ Finset.range k, ((1e10 : ℝ)⁻¹) ^ (k - i) = ∑ j ∈ Finset.range k,
                    ((1e10 : ℝ)⁻¹) ^ (j + 1) := by
                  rw [← Finset.sum_range_reflect]
                  refine Finset.sum_congr rfl fun j hj ↦ ?_
                  have hj' := Finset.mem_range.1 hj
                  congr 1; omega
                rw [hre]
                have h1 : ∑ j ∈ Finset.range k, ((1e10 : ℝ)⁻¹) ^ (j + 1) =
                    (1e10 : ℝ)⁻¹ * ∑ j ∈ Finset.range k, ((1e10 : ℝ)⁻¹) ^ j := by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
                rw [h1]
                have h2 : ∑ j ∈ Finset.range k, ((1e10 : ℝ)⁻¹) ^ j ≤ 2 := by
                  rw [geom_sum_eq (by norm_num : ((1e10 : ℝ)⁻¹) ≠ 1) k,
                    show ((1e10 : ℝ)⁻¹) ^ k - 1 = -(1 - ((1e10 : ℝ)⁻¹) ^ k) by ring,
                    show ((1e10 : ℝ)⁻¹) - 1 = -(1 - (1e10 : ℝ)⁻¹) by ring, neg_div_neg_eq,
                    div_le_iff₀ (by norm_num : (0 : ℝ) < 1 - (1e10 : ℝ)⁻¹)]
                  have : (0 : ℝ) ≤ ((1e10 : ℝ)⁻¹) ^ k := by positivity
                  norm_num; linarith
                have : (0 : ℝ) ≤ ∑ j ∈ Finset.range k, ((1e10 : ℝ)⁻¹) ^ j :=
                  Finset.sum_nonneg fun _ _ ↦ by positivity
                nlinarith
              nlinarith [hAk]
    rw [Finset.sum_range_succ]
    linarith [hΛ k (by omega)]
  have hup : ‖T'.pl.Glt (k + 1) t‖ ≤ 2.3 * T.pl.Aflat k := by
    calc ‖T'.pl.Glt (k + 1) t‖ ≤ ‖TowerEstimates.TowerData.GM T'.pl (k + 1) t‖ +
          ‖T'.pl.Glt (k + 1) t -
          TowerEstimates.TowerData.GM T'.pl (k + 1) t‖ := by
          have := norm_add_le (TowerEstimates.TowerData.GM T'.pl (k + 1) t) (T'.pl.Glt (k + 1) t -
              TowerEstimates.TowerData.GM T'.pl (k + 1) t)
          rwa [add_sub_cancel] at this
      _ ≤ 2 * (Real.exp 0.123 * T.pl.Aflat k) + 2.3e-8 * T.pl.Aflat k :=
        add_le_add (hGMle.trans hsumA) herr
      _ ≤ 2.3 * T.pl.Aflat k := by nlinarith [hAk]
  refine ⟨hup, fun ht0 ↦ ?_⟩
  subst ht0
  have hAkk : T'.pl.Agrad k (T.pl.t k) = T.pl.Aflat k := by
    rw [((hagree k le_rfl).1 (T.pl.t k) le_rfl).2.2.2.2]; rfl
  have holderK : ∑ i ∈ Finset.range k, T'.pl.Agrad i (T.pl.t k) ≤ 1.2e-10 * T.pl.Aflat k := by
    have hA' : ∀ i < k, T'.pl.Agrad i (T.pl.t k) ≤ Real.exp 0.123 * T.pl.Aflat i :=
      fun i hi ↦ hApast i (by omega)
    rcases Nat.lt_or_ge k 2 with hk2 | hk2
    · have hk1 : k = 1 := by omega
      subst hk1
      rw [Finset.sum_range_one]
      have h0 := hA' 0 (by omega)
      have hc := hAc 0 1 (by omega) le_rfl
      rw [pow_one] at hc
      nlinarith [hApos 0 (by omega), Real.exp_pos (0.123 : ℝ)]
    · calc ∑ i ∈ Finset.range k, T'.pl.Agrad i (T.pl.t k) ≤ ∑ i ∈ Finset.range k,
            Real.exp 0.123 * T.pl.Aflat i :=
            Finset.sum_le_sum fun i hi ↦ hA' i (Finset.mem_range.1 hi)
        _ = Real.exp 0.123 * ∑ i ∈ Finset.range k, T.pl.Aflat i := by rw [Finset.mul_sum]
        _ ≤ Real.exp 0.123 * ((1 + 2e-10) * T.pl.Aflat (k - 1)) := by
            refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
            have hsplit : ∑ i ∈ Finset.range k, T.pl.Aflat i = ∑ i ∈ Finset.range (k - 1),
                T.pl.Aflat i + T.pl.Aflat (k - 1) := by
              rw [show k = (k - 1) + 1 by omega, Finset.sum_range_succ, Nat.add_sub_cancel]
            have htail : ∑ i ∈ Finset.range (k - 1), T.pl.Aflat i ≤ 2e-10 * T.pl.Aflat (k - 1) := by
              have hterm : ∀ i ∈ Finset.range (k - 1), T.pl.Aflat i ≤
                  (1e10 : ℝ)⁻¹ ^ (k - 1 - i) * T.pl.Aflat (k - 1) := by
                intro i hi
                have hi' := Finset.mem_range.1 hi
                have h := hAc i (k - 1) (by omega) (by omega)
                have hp : 0 < (1e10 : ℝ) ^ (k - 1 - i) := by positivity
                rw [inv_pow, ← div_eq_inv_mul, le_div_iff₀ hp]; linarith
              refine (Finset.sum_le_sum hterm).trans ?_
              rw [← Finset.sum_mul]
              have hgeo : ∑ i ∈ Finset.range (k - 1), ((1e10 : ℝ)⁻¹) ^ (k - 1 - i) ≤ 2e-10 := by
                have hre : ∑ i ∈ Finset.range (k - 1), ((1e10 : ℝ)⁻¹) ^ (k - 1 - i) =
                    ∑ j ∈ Finset.range (k - 1), ((1e10 : ℝ)⁻¹) ^ (j + 1) := by
                  rw [← Finset.sum_range_reflect]
                  refine Finset.sum_congr rfl fun j hj ↦ ?_
                  have hj' := Finset.mem_range.1 hj
                  congr 1; omega
                rw [hre]
                have h1 : ∑ j ∈ Finset.range (k - 1), ((1e10 : ℝ)⁻¹) ^ (j + 1) =
                    (1e10 : ℝ)⁻¹ * ∑ j ∈ Finset.range (k - 1), ((1e10 : ℝ)⁻¹) ^ j := by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
                rw [h1]
                have h2 : ∑ j ∈ Finset.range (k - 1), ((1e10 : ℝ)⁻¹) ^ j ≤ 2 := by
                  rw [geom_sum_eq (by norm_num : ((1e10 : ℝ)⁻¹) ≠ 1) (k - 1),
                    show ((1e10 : ℝ)⁻¹) ^ (k - 1) - 1 = -(1 - ((1e10 : ℝ)⁻¹) ^ (k - 1)) by ring,
                    show ((1e10 : ℝ)⁻¹) - 1 = -(1 - (1e10 : ℝ)⁻¹) by ring, neg_div_neg_eq,
                    div_le_iff₀ (by norm_num : (0 : ℝ) < 1 - (1e10 : ℝ)⁻¹)]
                  have : (0 : ℝ) ≤ ((1e10 : ℝ)⁻¹) ^ (k - 1) := by positivity
                  norm_num; linarith
                nlinarith
              nlinarith [hApos (k - 1) (by omega)]
            rw [hsplit]; linarith
        _ ≤ 1.2e-10 * T.pl.Aflat k := by
            have hc := hAc (k - 1) k (by omega) le_rfl
            rw [show k - (k - 1) = 1 by omega, pow_one] at hc
            nlinarith [hApos (k - 1) (by omega), Real.exp_pos (0.123 : ℝ)]
  have hmain : T'.pl.Theta k (T.pl.t k) • T'.pl.xi k (T.pl.t k) =
      TowerEstimates.TowerData.GM T'.pl (k + 1) (T.pl.t k) - ∑ i ∈ Finset.range k,
        T'.pl.Theta i (T.pl.t k) • T'.pl.xi i (T.pl.t k) := by
    rw [hGMdef, Finset.sum_range_succ]; abel
  have holderN : ‖∑ i ∈ Finset.range k, T'.pl.Theta i (T.pl.t k) • T'.pl.xi i (T.pl.t k)‖ ≤
      1.2e-10 * T.pl.Aflat k :=
    (norm_sum_le _ _).trans (by simp_rw [hnormA]; exact holderK)
  constructor
  · have h1 : ‖T'.pl.Theta k (T.pl.t k) • T'.pl.xi k (T.pl.t k)‖ ≤ ‖T'.pl.Glt (k + 1) (T.pl.t k)‖ +
        ‖∑ i ∈ Finset.range k, T'.pl.Theta i (T.pl.t k) • T'.pl.xi i (T.pl.t k)‖ +
        ‖T'.pl.Glt (k + 1) (T.pl.t k) - TowerEstimates.TowerData.GM T'.pl (k + 1) (T.pl.t k)‖ := by
      rw [hmain]
      calc ‖TowerEstimates.TowerData.GM T'.pl (k + 1) (T.pl.t k) - ∑ i ∈ Finset.range k,
            T'.pl.Theta i (T.pl.t k) • T'.pl.xi i (T.pl.t k)‖
          ≤ ‖TowerEstimates.TowerData.GM T'.pl (k + 1) (T.pl.t k)‖ + ‖∑ i ∈ Finset.range k,
            T'.pl.Theta i (T.pl.t k) • T'.pl.xi i (T.pl.t k)‖ :=
            norm_sub_le _ _
        _ ≤ (‖T'.pl.Glt (k + 1) (T.pl.t k)‖ + ‖T'.pl.Glt (k + 1) (T.pl.t k) -
            TowerEstimates.TowerData.GM T'.pl (k + 1) (T.pl.t k)‖) +
              ‖∑ i ∈ Finset.range k, T'.pl.Theta i (T.pl.t k) • T'.pl.xi i (T.pl.t k)‖ := by
            gcongr
            have := norm_sub_le (T'.pl.Glt (k + 1) (T.pl.t k)) (T'.pl.Glt (k + 1) (T.pl.t k) -
                TowerEstimates.TowerData.GM T'.pl (k + 1) (T.pl.t k))
            rwa [sub_sub_cancel] at this
        _ = _ := by ring
    rw [hnormA k, hAkk] at h1
    nlinarith [hAk]
  · calc ‖T'.pl.Glt (k + 1) (T.pl.t k)‖ ≤ ‖TowerEstimates.TowerData.GM T'.pl (k + 1) (T.pl.t k)‖ +
          ‖T'.pl.Glt (k + 1) (T.pl.t k) - TowerEstimates.TowerData.GM T'.pl (k + 1)
            (T.pl.t k)‖ := by
          have := norm_add_le (TowerEstimates.TowerData.GM T'.pl (k + 1) (T.pl.t k))
              (T'.pl.Glt (k + 1) (T.pl.t k) - TowerEstimates.TowerData.GM T'.pl (k + 1) (T.pl.t k))
          rwa [add_sub_cancel] at this
      _ ≤ (‖∑ i ∈ Finset.range k, T'.pl.Theta i (T.pl.t k) • T'.pl.xi i (T.pl.t k)‖ +
          ‖T'.pl.Theta k (T.pl.t k) • T'.pl.xi k (T.pl.t k)‖) +
            ‖T'.pl.Glt (k + 1) (T.pl.t k) - TowerEstimates.TowerData.GM T'.pl (k + 1)
              (T.pl.t k)‖ := by
          gcongr
          rw [hGMdef, Finset.sum_range_succ]; exact norm_add_le _ _
      _ ≤ 1.2e-10 * T.pl.Aflat k + T.pl.Aflat k + 2.3e-8 * T.pl.Aflat k := by
        rw [hnormA k, hAkk]; linarith
      _ ≤ (1 + 1.2e-7) * T.pl.Aflat k := by nlinarith [hAk]

/-- The child gain stays below `exp (LamHi k - 9)` on `[t k, s]` when, for `s > t k`, the child node
has a kinematic realisation with small `mu`, stretch bounds and near exact `a` and `b`
coefficients. -/
private theorem growth_abs_le_exp_LamHi_of_kin (K : KOp) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ) (NStar Cr Cd Cn Cε En Nrow : ℝ → ℝ)
    (Kc : ThrConsts) (b : RingBaseParams g)
    (T : TowerData g κc Pr) (k : ℕ) (βnext Λnext aPrev' : ℝ)
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (c : Tower.ControlMember Tower.flatScheme) (T' : TowerData g κc Pr) (s : ℝ)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c βnext Λnext aPrev' s)
    (hB' : T'.BaseOKRing Cn b)
    (hpa : κc * (Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k) ≤ aPrev' ∧
      aPrev' ≤ κc * (Real.exp 0.123 * T.pl.Aflat k))
    (hcarS : StageCarried Cn T T' k s)
    (hcond : ∀ s' ∈ Icc (T.pl.t k) s, Tower.StageCond T.pl T'.pl k s')
    (hjets : ∀ s' ∈ Icc (T.pl.t k) s, StageJets Cε T' k s')
    (hEGc : ∀ t ∈ Icc (T.pl.t k) s, ‖(T'.nbg (k + 1) s).G t -
      T'.pl.Glt (k + 1) t‖ ≤ 0.01 * T.pl.Aflat k)
    (hlen : s - T.pl.t k ≤ 2)
    (hR : T.pl.t k < s → ∃ R : Layer.NodeRecipeKin κc (T'.pl.P (k + 1)).M (T'.nbg (k + 1) s),
      T'.IsKinOnRing (k + 1) s R ∧
      ContinuousOn (T'.nbg (k + 1) s).mu (Icc (T'.nbg (k + 1) s).tIn (T'.nbg (k + 1) s).τ) ∧
      ∫ t in (T'.nbg (k + 1) s).tIn..(T'.nbg (k + 1) s).τ, |(T'.nbg (k + 1) s).mu t| ≤ 1e-7 ∧
      (∀ t ∈ Icc (T.pl.t k) s, (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖R.xiN t‖ ∧
        ‖R.xiN t‖ ≤ 6.5 / T'.pl.psi0 (k + 1)) ∧
      (∀ t ∈ Icc (T.pl.t k) s, ∃ m : ℝ, |m| ≤ 1.00001 ∧ R.ad t = R.a0 t * m) ∧
      ((∀ t ∈ Icc (T.pl.t k) s, Real.exp ((T'.nbg (k + 1) s).imu t) ≤ 1.0000002) →
        ∀ t ∈ Icc (T.pl.t k) s, ∃ m : ℝ, |m| ≤ 1.00001 ∧ R.bd t = R.b0 t * m)) :
    ∀ u ∈ Icc (T.pl.t k) s, |T'.pl.growth (k + 1) u| ≤ Real.exp (T.LamHi k - 9) := by
  have hk : 1 ≤ k := hD.hk
  have hκ : 0 < κc := hD.kpos
  have hSR := hD.state.1
  have hA := hrun.1
  obtain ⟨-, -, hst, htks, -, -, -, haP, -, -, -, -, -, -, hkc, -⟩ := id hrun
  have htk' : T'.pl.t k = T.pl.t k := (hA.pl.times k le_rfl).1
  have htIn : T'.pl.tIn (k + 1) = T.pl.t k := by
    change T'.pl.t (k + 1 - 1) = _; rw [Nat.add_sub_cancel, htk']
  have hAk : 0 < T.pl.Aflat k := hSR.Aflat_pos k le_rfl
  have hθpos0 : 0 < T.pl.steerSched (k + 1) :=
    (Tower.steerSched_pos T.pl k (by unfold Tower.TowerData.frakA; exact mul_pos hκ hAk)
      (by unfold Tower.TowerData.rho; exact div_pos hAk (hSR.Aflat_pos (k - 1) (by omega)))
        (T'.pl.P (k + 1)) hst).1
  rcases eq_or_lt_of_le htks with hEq | htk
  · intro u hu
    have hu0 : u = T.pl.t k := le_antisymm (hEq ▸ hu.2) hu.1
    obtain ⟨-, -, hcoc⟩ := hkc (k + 1) (by omega) le_rfl
    have htI : T'.pl.tIn (k + 1) ∈ Icc (T'.pl.tIn (k + 1)) s := ⟨le_rfl, by rw [htIn]; exact htks⟩
    obtain ⟨-, -, hunit, hcyc⟩ := hcoc _ htI _ htI
    have hid : T'.pl.Rhat (k + 1) (T'.pl.tIn (k + 1)) (T'.pl.tIn (k + 1)) =
        ContinuousLinearMap.id ℝ R2 := by
      rw [hcyc]; exact Ring.mul_inverse_cancel _ hunit
    have hG1 : T'.pl.growth (k + 1) u = 1 := by
      change T'.pl.Rhat (k + 1) u (T'.pl.tIn (k + 1)) (e 0) 0 = 1
      rw [hu0, ← htIn, hid]; simp [e]
    rw [hG1, abs_one]
    have hσ0 : 0 ≤ T.pl.sigmaFlat k := Real.sqrt_nonneg _
    have hK0 : 0 ≤ 2 * T.pl.sigmaFlat k *
        (8 / (T.pl.steerSched (k + 1) * (κc * T.pl.Aflat k) ^ (-(1 / 3 : ℝ))) + 4) := by
      positivity
    change (1 : ℝ) ≤ Real.exp (T.LamHi k - 9)
    rw [Real.one_le_exp_iff]; unfold TowerData.LamHi; linarith
  obtain ⟨R, hKR, hμc, hmu, hstretchR, hda, hdb⟩ := hR htk
  have hIcc : Icc (T'.nbg (k + 1) s).tIn (T'.nbg (k + 1) s).τ = Icc (T.pl.t k) s := by
    change Icc (T'.pl.tIn (k + 1)) s = _; rw [htIn]
  obtain ⟨-, hA1, hAup, hAlo⟩ :=
    sfR_adapt_p15_aux_Aflat_child K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext Λnext
        aPrev' hD c T' s
    hrun hB' hcarS
  have hApos : 0 < (T'.nbg (k + 1) s).Aflat := by linarith
  set σ := (T'.nbg (k + 1) s).sigma κc with hσdef
  have hσval : σ = Real.sqrt (κc * (T'.nbg (k + 1) s).Aflat) := rfl
  have hσpos : 0 < σ := Real.sqrt_pos.2 (mul_pos hκ hApos)
  have hσle : σ ≤ 1.0489 * T.pl.sigmaFlat k := by
    have h1 : κc * (T'.nbg (k + 1) s).Aflat ≤ 1.1 * (κc * T.pl.Aflat k) := by
      have := mul_le_mul_of_nonneg_left hAup hκ.le; linarith
    have h2 : Real.sqrt (κc * (T'.nbg (k + 1) s).Aflat) ≤ Real.sqrt 1.1 * T.pl.sigmaFlat k := by
      rw [show T.pl.sigmaFlat k = Real.sqrt (κc * T.pl.Aflat k) from rfl,
          ← Real.sqrt_mul (by norm_num)]
      exact Real.sqrt_le_sqrt h1
    have h3 : Real.sqrt 1.1 ≤ 1.0489 := by cega
    exact h2.trans (mul_le_mul_of_nonneg_right h3 (Real.sqrt_nonneg _))
  have hσk0 : 0 ≤ T.pl.sigmaFlat k := Real.sqrt_nonneg _
  set ψs := T.pl.steerSched (k + 1) * (κc * T.pl.Aflat k) ^ (-(1 / 3 : ℝ)) with hψs
  have hθst : (T'.pl.P (k + 1)).steer = T.pl.steerSched (k + 1) := hst
  have hψrun : T'.pl.psi0 (k + 1) = T.pl.steerSched (k + 1) * aPrev' ^ (-(1 / 3 : ℝ)) := by
    change (T'.pl.P (k + 1)).steer * (T'.pl.P (k + 1)).aPrev ^ (-(1 / 3 : ℝ)) = _; rw [hθst, haP]
  have haPpos : 0 < aPrev' := by rw [← haP]; exact (T'.pl.P (k + 1)).aPrev_pos
  have hψ0 : 0 < T'.pl.psi0 (k + 1) := by
    rw [hψrun]; exact mul_pos hθpos0 (Real.rpow_pos_of_pos haPpos _)
  have hθpos : 0 < T.pl.steerSched (k + 1) := hθpos0
  have hψspos : 0 < ψs := mul_pos hθpos (Real.rpow_pos_of_pos (mul_pos hκ hAk) _)
  have hψcmp : ψs ≤ Real.exp 0.041 * T'.pl.psi0 (k + 1) := by
    rw [hψrun, hψs]
    have hbase : 0 < κc * T.pl.Aflat k := mul_pos hκ hAk
    have h1 : aPrev' ^ (-(1 / 3 : ℝ)) ≥ (κc * (Real.exp 0.123 * T.pl.Aflat k)) ^ (-(1 / 3 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos haPpos hpa.2 (by norm_num)
    have h2 : (κc * (Real.exp 0.123 * T.pl.Aflat k)) ^ (-(1 / 3 : ℝ)) =
        Real.exp (-0.041) * (κc * T.pl.Aflat k) ^ (-(1 / 3 : ℝ)) := by
      rw [show κc * (Real.exp 0.123 * T.pl.Aflat k) = Real.exp 0.123 * (κc * T.pl.Aflat k) by ring,
        Real.mul_rpow (Real.exp_pos _).le hbase.le, ← Real.exp_mul]; norm_num
    rw [h2] at h1
    have h3 : Real.exp 0.041 * Real.exp (-0.041) = 1 := by rw [← Real.exp_add]; norm_num
    calc T.pl.steerSched (k + 1) * (κc * T.pl.Aflat k) ^ (-(1 / 3 : ℝ))
        = Real.exp 0.041 * (T.pl.steerSched (k + 1) *
          (Real.exp (-0.041) * (κc * T.pl.Aflat k) ^ (-(1 / 3 : ℝ)))) := by
          grind
      _ ≤ Real.exp 0.041 * (T.pl.steerSched (k + 1) * aPrev' ^ (-(1 / 3 : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hθpos.le) (Real.exp_pos _).le
  have himu : ∀ t ∈ Icc (T.pl.t k) s, |(T'.nbg (k + 1) s).imu t| ≤ 1e-7 := by
    intro t ht
    have ht' : t ∈ Icc (T'.nbg (k + 1) s).tIn (T'.nbg (k + 1) s).τ := by rw [hIcc]; exact ht
    have hI : IntervalIntegrable (fun u ↦ |(T'.nbg (k + 1) s).mu u|) volume (T'.nbg (k + 1) s).tIn
        (T'.nbg (k + 1) s).τ :=
      (ContinuousOn.intervalIntegrable_of_Icc (show (T'.nbg (k + 1) s).tIn ≤
        (T'.nbg (k + 1) s).τ from by
        cas) hμc).abs
    have h1 : |(T'.nbg (k + 1) s).imu t| ≤ ∫ u in (T'.nbg (k + 1) s).tIn..t,
        |(T'.nbg (k + 1) s).mu u| := intervalIntegral.abs_integral_le_integral_abs ht'.1
    have h2 : (∫ u in (T'.nbg (k + 1) s).tIn..t, |(T'.nbg (k + 1) s).mu u|) ≤
        ∫ u in (T'.nbg (k + 1) s).tIn..(T'.nbg (k + 1) s).τ, |(T'.nbg (k + 1) s).mu u| :=
      intervalIntegral.integral_mono_interval le_rfl ht'.1 ht'.2
        (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) hI
    linarith [hmu]
  have hexp7 : ∀ x : ℝ, |x| ≤ 1e-7 → Real.exp x ≤ 1.0000002 ∧ Real.exp (-x) ≤ 1.0000002 := by
    intro x hx
    have key : ∀ y : ℝ, y ≤ 1e-7 → Real.exp y ≤ 1.0000002 := fun y hy ↦
      (Real.exp_le_exp.2 hy).trans (by cega)
    exact ⟨key x (abs_le.1 hx).2, key (-x) (by linarith [(abs_le.1 hx).1])⟩
  have hdb' := hdb (fun t ht ↦ (hexp7 _ (himu t ht)).1)
  set P : ℝ → ℝ := fun t ↦ σ * R.ac t with hP
  set Q : ℝ → ℝ := fun t ↦ σ * R.bc t with hQ
  set Kb : ℝ := T.pl.sigmaFlat k * (8 / ψs + 4) with hKb
  have hKb0 : 0 ≤ Kb := by positivity
  clear_value P Q Kb σ ψs
  have hGlt := ampwin_capAll_along_aux_Glt K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext
      Λnext aPrev' hD c T' s hrun
    hcond hjets
  have hPb : ∀ t ∈ Icc (T.pl.t k) s, |P t| ≤ Kb := by
    intro t ht
    obtain ⟨ma, hma, ha⟩ := hda t ht
    obtain ⟨hξlo, -⟩ := hstretchR t ht
    have hξpos : 0 < ‖R.xiN t‖ := lt_of_lt_of_le (by positivity) hξlo
    have hG : ‖(T'.nbg (k + 1) s).G t‖ ≤ 2.31 * T.pl.Aflat k := by
      have h1 := (hGlt t ht).1
      have h2 := hEGc t ht
      calc ‖(T'.nbg (k + 1) s).G t‖ ≤ ‖T'.pl.Glt (k + 1) t‖ + ‖(T'.nbg (k + 1) s).G t -
            T'.pl.Glt (k + 1) t‖ := by
            have :=
              norm_add_le (T'.pl.Glt (k + 1) t)
                  ((T'.nbg (k + 1) s).G t - T'.pl.Glt (k + 1) t); rwa [add_sub_cancel] at this
        _ ≤ 2.3 * T.pl.Aflat k + 0.01 * T.pl.Aflat k := add_le_add h1 h2
        _ = 2.31 * T.pl.Aflat k := by ring
    have ha0 : |R.a0 t| ≤ ‖(T'.nbg (k + 1) s).G t‖ / (‖R.xiN t‖ * (T'.nbg (k + 1) s).Aflat) := by
      change |Layer.aCoef (T'.nbg (k + 1) s).toBackground R.Xt t| ≤ _
      unfold Layer.aCoef
      have hxi : Layer.xiN R.Xt t = R.xiN t := rfl
      rw [hxi, abs_div, abs_neg, abs_of_pos (mul_pos (pow_pos hξpos 2) hApos)]
      have hcs : |inner ℝ (perp (R.xiN t)) ((T'.nbg (k + 1) s).G t)| ≤
          ‖R.xiN t‖ * ‖(T'.nbg (k + 1) s).G t‖ := by
        have := abs_real_inner_le_norm (perp (R.xiN t)) ((T'.nbg (k + 1) s).G t)
        rwa [Tower.frame2D_facts_aux_norm_perp] at this
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc |inner ℝ (perp (R.xiN t)) ((T'.nbg (k + 1) s).G t)| *
            (‖R.xiN t‖ * (T'.nbg (k + 1) s).Aflat) ≤
            ‖R.xiN t‖ * ‖(T'.nbg (k + 1) s).G t‖ * (‖R.xiN t‖ * (T'.nbg (k + 1) s).Aflat) :=
            mul_le_mul_of_nonneg_right hcs (by positivity)
        _ = ‖(T'.nbg (k + 1) s).G t‖ * (‖R.xiN t‖ ^ 2 * (T'.nbg (k + 1) s).Aflat) := by ring
    have ha0' : |R.a0 t| ≤ 3.27 := by
      refine ha0.trans ?_
      rw [div_le_iff₀ (by positivity)]
      have hs2 : (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≥ 0.7071 := by cega
      have hξ7 : 0.7071 ≤ ‖R.xiN t‖ := le_trans hs2 hξlo
      have hden : 0.7071 * ((1 - 2.4e-8) * T.pl.Aflat k) ≤ ‖R.xiN t‖ * (T'.nbg (k + 1) s).Aflat :=
        mul_le_mul hξ7 hAlo (by positivity) (norm_nonneg _)
      have h1 : ‖(T'.nbg (k + 1) s).G t‖ ≤ 3.27 * (0.7071 * ((1 - 2.4e-8) * T.pl.Aflat k)) :=
        hG.trans (by nlinarith [hAk])
      exact h1.trans (mul_le_mul_of_nonneg_left hden (by norm_num))
    have hac : |R.ac t| ≤ 3.28 := by
      change |R.ad t * Real.exp ((T'.nbg (k + 1) s).imu t)| ≤ _
      rw [ha, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      have h2 := (hexp7 _ (himu t ht)).1
      calc |R.a0 t| * |ma| * Real.exp ((T'.nbg (k + 1) s).imu t) ≤ 3.27 * 1.00001 * 1.0000002 :=
            mul_le_mul (mul_le_mul ha0' hma (abs_nonneg _) (by norm_num)) h2 (Real.exp_pos _).le
              (by positivity)
        _ ≤ 3.28 := by norm_num
    rw [hP, hKb]; change |σ * R.ac t| ≤ _
    rw [abs_mul, abs_of_pos hσpos]
    have h8 : 0 ≤ 8 / ψs := by positivity
    calc σ * |R.ac t| ≤ 1.0489 * T.pl.sigmaFlat k * 3.28 := mul_le_mul hσle hac (abs_nonneg _)
          (by positivity)
      _ = T.pl.sigmaFlat k * 3.440392 := by ring
      _ ≤ T.pl.sigmaFlat k * (8 / ψs + 4) := mul_le_mul_of_nonneg_left (by linarith) hσk0
  have hQb : ∀ t ∈ Icc (T.pl.t k) s, |Q t| ≤ Kb := by
    intro t ht
    obtain ⟨mb, hmb, hb⟩ := hdb' t ht
    obtain ⟨-, hξhi⟩ := hstretchR t ht
    have hb0 : |R.b0 t| ≤ ‖R.xiN t‖ := by
      change |Layer.bCoef R.Xt t| ≤ _; unfold Layer.bCoef
      have := PiLp.norm_apply_le (Layer.xiN R.Xt t) 0
      rwa [Real.norm_eq_abs] at this
    have hξhi' : ‖R.xiN t‖ ≤ 6.5 / T'.pl.psi0 (k + 1) := hξhi
    have hb0' : |R.b0 t| ≤ 6.5 * Real.exp 0.041 / ψs := by
      refine (hb0.trans hξhi').trans ?_
      rw [div_le_div_iff₀ hψ0 hψspos]
      nlinarith [hψcmp]
    have hbc : |R.bc t| ≤ 6.78 / ψs := by
      change |R.bd t * Real.exp (-(T'.nbg (k + 1) s).imu t)| ≤ _
      rw [hb, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      have h2 := (hexp7 _ (himu t ht)).2
      have he : Real.exp 0.041 ≤ 1.0420 := by cega
      have hnn : 0 ≤ 6.5 * Real.exp 0.041 / ψs := (abs_nonneg _).trans hb0'
      calc |R.b0 t| * |mb| * Real.exp (-(T'.nbg (k + 1) s).imu t) ≤
            (6.5 * Real.exp 0.041 / ψs) * 1.00001 * 1.0000002 :=
            mul_le_mul (mul_le_mul hb0' hmb (abs_nonneg _) hnn) h2 (Real.exp_pos _).le
              (mul_nonneg hnn (by norm_num))
        _ ≤ 6.78 / ψs := by
            have h4 : 6.5 * Real.exp 0.041 ≤ 6.773 := by
              linarith [mul_le_mul_of_nonneg_left he (by norm_num : (0 : ℝ) ≤ 6.5)]
            have h3 : 6.5 * Real.exp 0.041 * (1.00001 * 1.0000002) ≤ 6.78 :=
              (mul_le_mul_of_nonneg_right h4 (by norm_num)).trans (by norm_num)
            rw [show 6.5 * Real.exp 0.041 / ψs * 1.00001 * 1.0000002 =
                6.5 * Real.exp 0.041 * (1.00001 * 1.0000002) / ψs by ring]
            exact div_le_div_of_nonneg_right h3 hψspos.le
    rw [hQ, hKb]; change |σ * R.bc t| ≤ _
    rw [abs_mul, abs_of_pos hσpos]
    calc σ * |R.bc t| ≤ 1.0489 * T.pl.sigmaFlat k * (6.78 / ψs) := mul_le_mul hσle hbc
          (abs_nonneg _) (by positivity)
      _ = T.pl.sigmaFlat k * (7.111542 / ψs) := by ring
      _ ≤ T.pl.sigmaFlat k * (8 / ψs + 4) := by
          refine mul_le_mul_of_nonneg_left ?_ hσk0
          have : 7.111542 / ψs ≤ 8 / ψs := div_le_div_of_nonneg_right (by norm_num) hψspos.le
          linarith
  obtain ⟨hGc, hWc, hGd', hWd', hG0, hW0⟩ :=
    gain_le_apriori_aux_ode T' (k + 1) s R hKR hμc (by rw [htIn]; exact htks)
  rw [htIn] at hGc hWc hGd' hWd' hG0 hW0
  have hGd : ∀ t ∈ Ioo (T.pl.t k) s, HasDerivAt (T'.pl.growth (k + 1)) (P t * T'.pl.whatD (k + 1) t)
      t := fun t ht ↦ by
    rw [hP, hσdef]; exact hGd' t ht
  have hWd : ∀ t ∈ Ioo (T.pl.t k) s, HasDerivAt (T'.pl.whatD (k + 1)) (Q t * T'.pl.growth (k + 1) t)
      t := fun t ht ↦ by
    rw [hQ, hσdef]; exact hWd' t ht
  intro u hu
  have h := pairLaw_abs_le_exp (T'.pl.growth (k + 1)) (T'.pl.whatD (k + 1)) P Q (T.pl.t k) s Kb hKb0
      hGc hWc hGd hWd
    (fun t ht ↦ hPb t (Ioo_subset_Icc_self ht)) (fun t ht ↦ hQb t (Ioo_subset_Icc_self ht)) u hu
  rw [hG0, hW0] at h
  have h1 : Real.sqrt ((1 : ℝ) ^ 2 + 0 ^ 2) = 1 := by norm_num
  rw [h1, one_mul] at h
  refine h.trans ?_
  rw [Real.exp_le_exp]
  have hKdef : T.LamHi k - 9 = 2 * Kb + 1 := by
    rw [hKb, hψs]; unfold TowerData.LamHi; ring
  rw [hKdef]
  have h2 : Kb * (u - T.pl.t k) ≤ Kb * 2 :=
    mul_le_mul_of_nonneg_left (by linarith [hu.2, hlen]) hKb0
  linarith

/-- Along a run with the stage records and carried bounds, the growth of layer `k + 1` stays below
`exp(LamHi - 9)`. -/
theorem gain_le_LamHi (K : KOp) (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ) (NStar Cr Cd Cn Cε En Nrow : ℝ → ℝ)
    (Kc : ThrConsts) (b : RingBaseParams g)
    (T : TowerData g κc Pr) (k : ℕ) (βnext Λnext aPrev' : ℝ)
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (c : Tower.ControlMember Tower.flatScheme) (T' : TowerData g κc Pr) (s : ℝ)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c βnext Λnext aPrev' s)
    (hB' : T'.BaseOKRing Cn b)
    (hpa : κc * (Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k) ≤ aPrev' ∧
      aPrev' ≤ κc * (Real.exp 0.123 * T.pl.Aflat k))
    (hrec : ∀ s' ∈ Icc (T.pl.t k) s,
      StageRecords (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr Cε En T T' k s' ∧
      StageCarried Cn T T' k s')
    (hEGc : ∀ t ∈ Icc (T.pl.t k) s, ‖(T'.nbg (k + 1) s).G t -
      T'.pl.Glt (k + 1) t‖ ≤ 0.01 * T.pl.Aflat k)
    (hlen : s - T.pl.t k ≤ 2) :
    ∀ u ∈ Icc (T.pl.t k) s, |T'.pl.growth (k + 1) u| ≤ Real.exp (T.LamHi k - 9) := by
  have hA := hrun.1
  obtain ⟨-, -, -, htks, -, -, -, -, -, -, -, -, -, -, -, -⟩ := id hrun
  have htk' : T'.pl.t k = T.pl.t k := (hA.pl.times k le_rfl).1
  have htIn : T'.pl.tIn (k + 1) = T.pl.t k := by
    change T'.pl.t (k + 1 - 1) = _; rw [Nat.add_sub_cancel, htk']
  obtain ⟨⟨-, -, -, -, -, -, hP49, -⟩, hcarS⟩ := hrec s ⟨htks, le_rfl⟩
  refine growth_abs_le_exp_LamHi_of_kin K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext Λnext
      aPrev' hD c T' s hrun hB' hpa
    hcarS (fun t ht ↦ (hrec t ht).1.1) (fun t ht ↦ (hrec t ht).1.2.2.2.2.1) hEGc hlen fun htk ↦ ?_
  obtain ⟨R, hKR, -, Kc', hRH, -, εr, hεr, hDr⟩ := (hP49 htk).1
  have hIcc : Icc (T'.nbg (k + 1) s).tIn (T'.nbg (k + 1) s).τ = Icc (T.pl.t k) s := by
    change Icc (T'.pl.tIn (k + 1)) s = _; rw [htIn]
  refine ⟨R, hKR, hDr.mu_cont, hDr.mu_small, fun t ht ↦
      hRH.stretch t (by rw [hIcc]; exact ht), fun t ht ↦ ?_,
    fun _ t ht ↦ ?_⟩
  · obtain ⟨εa, hεa, ha⟩ := hDr.dress_a t (by rw [hIcc]; exact ht)
    refine ⟨1 + εa, ?_, ha⟩
    have := abs_add_le (1 : ℝ) εa; rw [abs_one] at this; linarith [hεa.trans hεr]
  · obtain ⟨εb, hεb, hb⟩ := hDr.dress_b t (by rw [hIcc]; exact ht)
    refine ⟨1 + εb, ?_, hb⟩
    have := abs_add_le (1 : ℝ) εb; rw [abs_one] at this; linarith [hεb.trans hεr]

/-- Caps of the amplitude window along a run: the growth of layer `k + 1` stays below
`exp(LamHi - 9)`, and if it stays below `32 e^(Λnext)` then `growth · θ_seed ≤ 32 θ_park`. -/
theorem ampwin_capAll_along {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles} (K : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ) (NStar Cr Cd Cn Cε En Nrow : ℝ → ℝ)
    (Kc : ThrConsts) (b : RingBaseParams g)
    (T : TowerData g κc Pr) (k : ℕ) (βnext Λnext aPrev' : ℝ)
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (c : Tower.ControlMember Tower.flatScheme) (T' : TowerData g κc Pr) (s : ℝ)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c βnext Λnext aPrev' s)
    (hB' : T'.BaseOKRing Cn b)
    (hreg : T'.RunRegular k s)
    (hpa : κc * (Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k) ≤ aPrev' ∧
      aPrev' ≤ κc * (Real.exp 0.123 * T.pl.Aflat k))
    (hlen : s - T.pl.t k ≤ 2)
    (hcar : ∀ s' ∈ Icc (T.pl.t k) s, StageCarried Cn T T' k s')
    (hpre : ∀ s' ∈ Icc (T.pl.t k) s, Tower.StageCond T.pl T'.pl k s' ∧
      StagePDE (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k s' ∧
      StageSizes (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k s' ∧
      StageJets Cε T' k s')
    (hEGc : ∀ t ∈ Icc (T.pl.t k) s, ‖(T'.nbg (k + 1) s).G t -
      T'.pl.Glt (k + 1) t‖ ≤ 0.01 * T.pl.Aflat k)
    (hκC : ∀ u ∈ Icc (T.pl.t k) s,
      |(T'.nbg (k + 1) u).kappaC u / (κc * T'.conjFactor (k + 1) u) - 1| ≤ 1e-6)
    (hmu : ∫ t in (T'.nbg (k + 1) s).tIn..(T'.nbg (k + 1) s).τ,
      |(T'.nbg (k + 1) s).mu t| ≤ 1e-7) :
    (∀ u ∈ Icc (T.pl.t k) s, |T'.pl.growth (k + 1) u| ≤ Real.exp (T.LamHi k - 9)) ∧
    ((∀ u ∈ Icc (T.pl.t k) s, T'.pl.growth (k + 1) u ≤ 32 * Real.exp Λnext) →
      ∀ u ∈ Icc (T.pl.t k) s, T'.pl.growth (k + 1) u * (T'.pl.P (k + 1)).thetaSeed ≤
        32 * (T'.pl.P (k + 1)).thetaPark) := by
  have hseed := (Layer.thetaSeed_eq_exp (T'.pl.P (k + 1))).1
  have hk : 1 ≤ k := hD.hk
  have hκ : 0 < κc := hD.kpos
  have hA := hrun.1
  obtain ⟨-, -, -, htks, -, -, -, -, -, -, -, -, -, -, -, -⟩ := id hrun
  have htk' : T'.pl.t k = T.pl.t k := (hA.pl.times k le_rfl).1
  have htIn : T'.pl.tIn (k + 1) = T.pl.t k := by
    change T'.pl.t (k + 1 - 1) = _; rw [Nat.add_sub_cancel, htk']
  have hcarS := hcar s ⟨htks, le_rfl⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hreal, -, -⟩ := id hrun
  obtain ⟨-, -, -, -, -, -, hΛ', -⟩ := id hrun
  refine ⟨growth_abs_le_exp_LamHi_of_kin K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext Λnext
      aPrev' hD c T' s hrun hB' hpa
    hcarS (fun t ht ↦ (hpre t ht).1) (fun t ht ↦ (hpre t ht).2.2.2) hEGc hlen fun htk ↦
      ?_, fun hΛall u hu ↦ ?_⟩
  · obtain ⟨R, hKR, -⟩ := hreal (k + 1) (by omega) le_rfl
    have hIcc : Icc (T'.nbg (k + 1) s).tIn (T'.nbg (k + 1) s).τ = Icc (T.pl.t k) s := by
      change Icc (T'.pl.tIn (k + 1)) s = _; rw [htIn]
    have hNpos : 0 < T'.pl.N (k + 1) := by
      unfold Tower.TowerData.N; rw [ite_eq_right (Nat.succ_ne_zero k)]; exact Real.exp_pos _
    have hH2 := (hcarS.2.2.2.2.2.2.2.2.1 htk).2
    obtain ⟨-, hμc, -, -⟩ := nbg_regular_along_run g κc Pr K hK χ₀ hχ η b T T' k c βnext Λnext
        aPrev' s hrun hreg (k + 1)
      (by omega) le_rfl (by rw [htIn]; exact htk)
    refine ⟨R, hKR, hμc, hmu, fun t ht ↦ ?_,
      fun t ht ↦ ⟨1, by norm_num, by rw [mul_one]; exact (hKR.exact t (by rw [hIcc]; exact ht)).1⟩,
        fun he t ht ↦ ?_⟩
    · have htI : t ∈ Icc (T'.pl.tIn (k + 1)) s := by rw [htIn]; exact ht
      obtain ⟨hlo, hhi⟩ := hH2 t htI
      have hx : ‖T'.pl.xi (k + 1) t‖ = T'.pl.N (k + 1) * ‖T'.pl.xiN (k + 1) t‖ := by
        unfold Tower.TowerData.xi; rw [norm_smul, Real.norm_of_nonneg hNpos.le]
      rw [hx] at hlo hhi
      rw [← hKR.xiN_eq t htI]
      constructor
      · rw [mul_comm ((2 : ℝ) ^ (-(1 / 2 : ℝ)))
            (T'.pl.N (k + 1))] at hlo; exact le_of_mul_le_mul_left hlo hNpos
      · rw [show 6.5 * T'.pl.N (k + 1) / T'.pl.psi0 (k + 1) =
            T'.pl.N (k + 1) * (6.5 / T'.pl.psi0 (k + 1)) by ring] at hhi
        exact le_of_mul_le_mul_left hhi hNpos
    · have ht' : t ∈ Icc (T'.nbg (k + 1) s).tIn (T'.nbg (k + 1) s).τ := by rw [hIcc]; exact ht
      obtain ⟨-, hb⟩ := hKR.exact t ht'
      have hkr := (manR_laws_aux_kread T' (k + 1) s t (by rw [htIn]; exact ht.1) ht.2).1
      have hcf : T'.conjFactor (k + 1) t = Real.exp ((T'.nbg (k + 1) s).imu t) :=
        conjFactor_eq_exp_imu K hK χ₀ hχ η b T T' k c βnext Λnext aPrev' s hrun hreg
          (k + 1) le_rfl s
          ⟨by rw [htIn]; exact htks, le_rfl⟩ t (by rw [htIn]; exact ht)
      have hκt := hκC t ht
      rw [← hkr, hcf] at hκt
      refine ⟨(T'.nbg (k + 1) s).kappaC t / κc, ?_, ?_⟩
      · have he := he t ht
        have hepos : 0 < Real.exp ((T'.nbg (k + 1) s).imu t) := Real.exp_pos _
        have hq : (T'.nbg (k + 1) s).kappaC t / κc =
            (T'.nbg (k + 1) s).kappaC t / (κc * Real.exp ((T'.nbg (k + 1) s).imu t)) *
              Real.exp ((T'.nbg (k + 1) s).imu t) := by
          grind
        rw [hq, abs_mul, abs_of_pos hepos]
        have h3 : |(T'.nbg (k + 1) s).kappaC t / (κc * Real.exp ((T'.nbg (k + 1) s).imu t))| ≤
            1 + 1e-6 := by
          obtain ⟨h1, h2⟩ := abs_le.mp hκt
          exact abs_le.mpr ⟨by linarith only [h1], by linarith only [h2]⟩
        calc |(T'.nbg (k + 1) s).kappaC t / (κc * Real.exp ((T'.nbg (k + 1) s).imu t))| *
              Real.exp ((T'.nbg (k + 1) s).imu t)
            ≤ (1 + 1e-6) * 1.0000002 := mul_le_mul h3 he hepos.le (by norm_num)
          _ ≤ 1.00001 := by norm_num
      · have hb' : κc * R.bd t = (T'.nbg (k + 1) s).kappaC t * R.b0 t := hb
        field_simp
        linarith [hb']
  · rw [hseed, hΛ']
    have hE : Real.exp Λnext * Real.exp (-Λnext) = 1 := by rw [← Real.exp_add]; simp
    calc T'.pl.growth (k + 1) u * ((T'.pl.P (k + 1)).thetaPark * Real.exp (-Λnext))
        ≤ 32 * Real.exp Λnext * ((T'.pl.P (k + 1)).thetaPark * Real.exp (-Λnext)) :=
          mul_le_mul_of_nonneg_right (hΛall u hu) (by positivity)
      _ = 32 * (T'.pl.P (k + 1)).thetaPark * (Real.exp Λnext * Real.exp (-Λnext)) := by ring
      _ = 32 * (T'.pl.P (k + 1)).thetaPark := by rw [hE, mul_one]

end Gain21

/-- A run inside the horizon `t_k + 1.09/σ_{k-1} + 3.75/(...)` lasts at most 2. -/
theorem hfam_of_Lr_aux_len2 {g : RingGeom} {κc : ℝ} {Pr : Profiles} (K : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ) (NStar Cr Cd Cn Cε En Nrow : ℝ → ℝ)
    (Kc : ThrConsts)
    (b : RingBaseParams g) (T : TowerData g κc Pr) (k : ℕ) (βnext : ℝ)
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (t₁ : ℝ) (hlenS : t₁ ≤ T.pl.t k + (1.09 / T.pl.sigmaFlat (k - 1) +
      3.75 / (T.pl.steerSched (k + 1) *
        (κc * Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k) ^ (1 / 6 : ℝ)))) :
    t₁ - T.pl.t k ≤ 2 := by
  have hSR := hD.state.1
  have hk : 1 ≤ k := hD.hk
  have hκ : 0 < κc := hD.kpos
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hlast⟩ :=
    schedule_sizes_ring (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) T Cn k hD.state
  obtain ⟨hςk, h12k, -⟩ := hlast k hk le_rfl
  obtain ⟨-, hσmono, -⟩ := TowerEstimates.TowerData.aflat_chain T.pl k hSR.toStateCore
  have hAfk : 0 < T.pl.Aflat k := hSR.Aflat_pos k le_rfl
  have hAfk1 : 0 < T.pl.Aflat (k - 1) := hSR.Aflat_pos (k - 1) (by omega)
  have hF : 0 < T.pl.frakA k := by unfold Tower.TowerData.frakA; exact mul_pos hκ hAfk
  have hfA0 : T.pl.frakA 0 = 1e5 := by
    unfold Tower.TowerData.frakA
    rw [TowerEstimates.TowerData.schedule_prefix_aux_aflat0]
    exact hD.base.normalisation
  have hσ0 : T.pl.sigmaFlat 0 = Real.sqrt 1e5 := by
    unfold Tower.TowerData.sigmaFlat; rw [← hfA0]; unfold Tower.TowerData.frakA; rfl
  have hσk1 : 316 ≤ T.pl.sigmaFlat (k - 1) := by
    have h1 : T.pl.sigmaFlat 0 ≤ T.pl.sigmaFlat (k - 1) := hσmono 0 (k - 1) (by omega) (by omega)
    have h2 : (316 : ℝ) ≤ Real.sqrt 1e5 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    linarith [hσ0 ▸ h2]
  have hθpos : 0 < T.pl.steerSched (k + 1) :=
    sfR_book_aux_steerSched_pos hSR hκ (k + 1) (by omega) le_rfl
  have c4 : t₁ - T.pl.t k ≤ T.pl.varsigma k := by
    have hσinv : 1.09 / T.pl.sigmaFlat (k - 1) = 1.09 * T.pl.frakA (k - 1) ^ (-(1 / 2 : ℝ)) := by
      unfold Tower.TowerData.sigmaFlat Tower.TowerData.frakA
      rw [Real.sqrt_eq_rpow, Real.rpow_neg (mul_nonneg hκ.le hAfk1.le), div_eq_mul_inv]
    have hsix : 0.999 * T.pl.frakA k ^ (1 / 6 : ℝ) ≤ (κc * Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k) ^
        (1 / 6 : ℝ) := by
      have e1 : κc * Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k =
          Real.exp (-(1e-6 : ℝ)) * T.pl.frakA k := by
        unfold Tower.TowerData.frakA; ring
      rw [e1, Real.mul_rpow (Real.exp_pos _).le hF.le, ← Real.exp_mul]
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hF.le _)
      have := Real.add_one_le_exp (-(1e-6 : ℝ) * (1 / 6)); norm_num at this ⊢; linarith
    have hden : 0 < T.pl.steerSched (k + 1) * (0.999 * T.pl.frakA k ^ (1 / 6 : ℝ)) := by positivity
    have hden2 : 0 < T.pl.steerSched (k + 1) * T.pl.frakA k ^ (1 / 6 : ℝ) := by positivity
    have hterm2 :
        3.75 / (T.pl.steerSched (k + 1) *
          (κc * Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k) ^ (1 / 6 : ℝ)) ≤
        3.8 * (T.pl.steerSched (k + 1))⁻¹ * T.pl.frakA k ^ (-(1 / 6 : ℝ)) := by
      have h1 :
          3.75 / (T.pl.steerSched (k + 1) *
            (κc * Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k) ^ (1 / 6 : ℝ)) ≤
          3.75 / (T.pl.steerSched (k + 1) * (0.999 * T.pl.frakA k ^ (1 / 6 : ℝ))) :=
        div_le_div_of_nonneg_left (by norm_num) hden (mul_le_mul_of_nonneg_left hsix hθpos.le)
      refine h1.trans ?_
      have e2 : 3.8 * (T.pl.steerSched (k + 1))⁻¹ * T.pl.frakA k ^ (-(1 / 6 : ℝ)) =
          3.8 / (T.pl.steerSched (k + 1) * T.pl.frakA k ^ (1 / 6 : ℝ)) := by
        rw [Real.rpow_neg hF.le, mul_assoc, ← mul_inv, ← div_eq_mul_inv]
      rw [e2, div_le_div_iff₀ hden hden2]
      have e3 : 3.8 * (T.pl.steerSched (k + 1) * (0.999 * T.pl.frakA k ^ (1 / 6 : ℝ))) =
          3.7962 * (T.pl.steerSched (k + 1) * T.pl.frakA k ^ (1 / 6 : ℝ)) := by ring
      rw [e3]; nlinarith
    unfold Tower.TowerData.varsigma
    rw [hσinv] at hlenS
    linarith
  have h2 : T.pl.varsigma k ≤ 2 := by nlinarith [hςk]
  linarith

end Tower
end EulerBlowup.Ring
