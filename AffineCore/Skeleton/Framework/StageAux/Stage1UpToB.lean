/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Framework.ODE.Solution
import AffineCore.Skeleton.Framework.PlantBridge

public import AffineCore.Skeleton.Statement.StageAnalysis.Induction
import AffineCore.Skeleton.Statement.StageAnalysis.Stage1
public import AffineCore.Skeleton.Statement.StageAnalysis.Stage1Landing
import AffineCore.Skeleton.Framework.InstanceFacts
import AffineCore.Skeleton.Framework.StageAux.Conclusions
public import AffineCore.Skeleton.Framework.StageAux.Stage1Run
import AffineCore.Skeleton.Framework.StageAux.BaseCase
import AffineCore.Skeleton.Framework.StageAux.Stage1Readout
import CAS.CEGA
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Data.NNRat.Floor
import Mathlib.Data.Nat.Choose.Multinomial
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
# Lemma S (a), (J), (H4) and the per-stage clauses up to the second planting

More clauses of `ReadoutFactsUpTo` up to `tIn 2`. The angle `psi` is `0` before the first steer and
is smooth with derivative `psidot` on `[0, tB 0)`, glued from zero to the trajectory
(`contDiffOn_Ico_glue`, `psi_facts`), which gives Lemma S (a) (`a_upTo_two_of_conclusions`). The
smoothness and hit clause (J), the integral bounds (H4) and the per-stage clauses `LandingBounds`
follow from Propositions 4.6, 4.7 and 4.12 (f) for the first stage.
-/

public section

noncomputable section

open Set MeasureTheory
open BoussinesqBlowup
open scoped ContDiff

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace Stage1UpToB

/-- At most one layer is planted before `tIn 2`. -/
theorem not_plantedBefore_two (S : SkeletonReadout) {m : ℕ} (hm : 2 ≤ m)
    (h : StageAnalysis.PlantedBefore S (S.tIn 2) m) : False :=
  absurd (h 2 (by norm_num) hm) (lt_irrefl _)

/-- During the first growth and blend, `Theta < 0`, `Pamp > 0` and `|Omega| = N Pamp / sigma 0`. -/
private theorem growth_Omega (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout)
    (hN1 : 0 < N1) (hσ0 : 0 < S.sigma 0) (h47 : StageAnalysis.FirstStageGrowth P N1 k S) {t : ℝ}
    (ht : t ∈ Icc (S.tIn 1) (S.tOne 1)) :
    S.Theta 1 t < 0 ∧ 0 < S.Pamp 1 t ∧
      |S.Omega 1 t| = N P N1 1 * S.Pamp 1 t / S.sigma 0 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hP, hslope⟩ := h47.1 t ht
  have hseed : thetaSeed P N1 k 1 < 0 := by
    unfold thetaSeed
    have : (0 : ℝ) < N P N1 1 := hN1
    exact neg_neg_of_pos (Real.rpow_pos_of_pos this _)
  have hPpos : 0 < S.Pamp 1 t := by
    rw [hP]
    exact mul_pos (neg_pos.2 hseed) (Real.exp_pos _)
  have hΘ : S.Theta 1 t < 0 := by
    have : S.Pamp 1 t = -S.Theta 1 t := rfl
    linarith
  refine ⟨hΘ, hPpos, ?_⟩
  have hsl : S.Omega 1 t / S.Theta 1 t = N P N1 1 / S.sigma 0 := hslope
  have hΩ : S.Omega 1 t = N P N1 1 / S.sigma 0 * S.Theta 1 t := by grind
  have hNpos : (0 : ℝ) < N P N1 1 := hN1
  rw [hΩ, abs_mul, abs_of_pos (div_pos hNpos hσ0), abs_of_neg hΘ]
  change N P N1 1 / S.sigma 0 * -S.Theta 1 t = N P N1 1 * -S.Theta 1 t / S.sigma 0
  ring

/-- The per-stage clauses up to `tIn 2` from the first-stage items and the window inequalities. -/
theorem plus_upTo_two_of_items (W : StageWindows) (P : DesignParams) (ε N1 : ℝ) (k : ℕ → ℕ)
    (S : SkeletonReadout) (hP : P.Admissible) (hN1 : 0 < N1) (hε : 0 ≤ ε)
    (htimes : S.tIn 1 < S.tA 1 ∧ S.tA 1 < S.tOne 1 ∧ S.tOne 1 < S.tB 1 ∧ S.tB 1 = S.tIn 2)
    (hσ0 : 0 < S.sigma 0)
    (h46 : ∀ t ∈ Icc (S.tIn 1) (S.tB 1), StageAnalysis.FirstStageFrame P N1 k S t)
    (h47 : StageAnalysis.FirstStageGrowth P N1 k S)
    (h48 : StageAnalysis.FirstStageSteerAt W P N1 k S (S.lam 1))
    (h410 : StageAnalysis.FirstStageKick P N1 k S) (h411 : StageAnalysis.FirstKickChoice W P N1 k S)
    (hGallLo : W.GallLo ≤ 1) (hGallHi : 2 + P.Lambda1⁻¹ ≤ W.GallHi) (hGlo : W.Glo ≤ 1 + Real.log 2)
    (hGhi : 2 + P.Lambda1⁻¹ ≤ W.Ghi) (hcv1 : P.cv1 ≤ W.COmHat) (hCO : 1 ≤ W.COmHat) :
    StageAnalysis.LandingBoundsUpTo W P ε N1 k S (S.tIn 2) := by
  obtain ⟨htin_ta, hta_t1, ht1_tb, _⟩ := htimes
  intro m hm hpb
  rcases Nat.lt_or_ge m 2 with hm1 | hm2
  swap
  · exact (not_plantedBefore_two S hm2 hpb).elim
  have hm_eq : m = 1 := by omega
  subst hm_eq
  simp only [StageAnalysis.PlusItem, show (1 : ℕ) - 1 = 0 from rfl]
  have hgb : ∀ t ∈ Icc (S.tIn 1) (S.tOne 1),
      |S.Omega 1 t| = N P N1 1 * S.Pamp 1 t / S.sigma 0 ∧ 0 < S.Pamp 1 t := fun t ht ↦
    ⟨(growth_Omega P N1 k S hN1 hσ0 h47 ht).2.2, (growth_Omega P N1 k S hN1 hσ0 h47 ht).2.1⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hlam, -, hΩtB, -, -, -, -, -, -, -, hlamlo,
      hlamhi, hPmono,
    -, hglo2, hghi2, -⟩ := h411
  rw [Stage1Readout.Lam_one] at hlamlo hlamhi hghi2
  obtain ⟨_, -, hPtA, hPt1, -, -⟩ := h47
  have hNpos : (0 : ℝ) < N P N1 1 := hN1
  have hPtApos : 0 < S.Pamp 1 (S.tA 1) := by rw [hPtA]; exact Real.rpow_pos_of_pos hNpos _
  have hPt1pos : 0 < S.Pamp 1 (S.tOne 1) := by grind
  have hratio1 : S.Pamp 1 (S.tOne 1) / S.Pamp 1 (S.tA 1) = Real.exp 1 := by cas
  have hsin : 0 < Real.sin P.sStar :=
    Real.sin_pos_of_pos_of_lt_pi hP.sStar_pos (hP.sStar_lt_one.trans (by cega))
  have hsteer : ∀ t ∈ S.Swin 1,
      |S.phi 1 t| ≤ 6 / 5 * P.zPlus ∧ 0 ≤ S.psi t ∧ S.psi t ≤ P.psiPlus ∧ S.Theta 1 t < 0 ∧
      |S.Omega 1 t| ≤ P.cv1 * N P N1 1 * S.Pamp 1 t / S.sigma 0 ∧ 0 < S.Pamp 1 t ∧
      1 ≤ Real.log (S.Pamp 1 t / S.Pamp 1 (S.tA 1)) ∧
      Real.log (S.Pamp 1 t / S.Pamp 1 (S.tA 1)) ≤ 2 + P.Lambda1⁻¹ := by
    intro t ht
    obtain ⟨-, -, -, hpsi0, hpsiP, -, hphi_abs, -⟩ := h48.2.2.2.2.1 t ht
    obtain ⟨hΘ, -, hΩ⟩ := h410.2.2 t ht
    have hPt : S.Pamp 1 (S.tOne 1) ≤ S.Pamp 1 t := hPmono ⟨le_rfl, ht1_tb.le⟩ ht ht.1
    have hPt' : S.Pamp 1 t ≤ S.Pamp 1 (S.tB 1) := hPmono ht ⟨ht1_tb.le, le_rfl⟩ ht.2
    have hPpos : 0 < S.Pamp 1 t := lt_of_lt_of_le hPt1pos hPt
    refine ⟨hphi_abs, hpsi0, hpsiP, hΘ, hΩ, hPpos, ?_, ?_⟩
    · rw [← Real.log_exp 1, ← hratio1]
      exact Real.log_le_log (div_pos hPt1pos hPtApos) (div_le_div_of_nonneg_right hPt hPtApos.le)
    · refine le_trans (Real.log_le_log (div_pos hPpos hPtApos)
        (div_le_div_of_nonneg_right hPt' hPtApos.le)) hghi2
  have hNσ : ∀ t, 0 < S.Pamp 1 t → 0 ≤ N P N1 1 * S.Pamp 1 t / S.sigma 0 := fun t hp ↦
    div_nonneg (mul_nonneg hNpos.le hp.le) hσ0.le
  have hW : ∀ t ∈ S.Wwin 1, |S.Omega 1 t| ≤ W.COmHat * N P N1 1 * S.Pamp 1 t / S.sigma 0 := by
    intro t ht
    rcases le_or_gt t (S.tOne 1) with hle | hlt
    · obtain ⟨heq, hp⟩ := hgb t ⟨ht.1, hle⟩
      rw [heq]
      have := hNσ t hp
      calc N P N1 1 * S.Pamp 1 t / S.sigma 0 = 1 * (N P N1 1 * S.Pamp 1 t / S.sigma 0) := by ring
        _ ≤ W.COmHat * (N P N1 1 * S.Pamp 1 t / S.sigma 0) := by gcongr
        _ = W.COmHat * N P N1 1 * S.Pamp 1 t / S.sigma 0 := by ring
    · obtain ⟨-, -, -, -, hΩ, hp, -, -⟩ := hsteer t ⟨hlt.le, ht.2⟩
      have := hNσ t hp
      calc |S.Omega 1 t| ≤ P.cv1 * N P N1 1 * S.Pamp 1 t / S.sigma 0 := hΩ
        _ = P.cv1 * (N P N1 1 * S.Pamp 1 t / S.sigma 0) := by ring
        _ ≤ W.COmHat * (N P N1 1 * S.Pamp 1 t / S.sigma 0) := by gcongr
        _ = W.COmHat * N P N1 1 * S.Pamp 1 t / S.sigma 0 := by ring
  have htb_mem : S.tB 1 ∈ S.Swin 1 := ⟨ht1_tb.le, le_rfl⟩
  obtain ⟨δ, hδ, hZ0⟩ := h48.2.1
  have hZtb : S.ZsteerAt P N1 k 1 (S.lam 1) (S.tB 1) = 0 := hZ0 _ (by linarith)
  obtain ⟨-, -, -, -, -, hphi_eq, -, -, hz0Z, -⟩ := h48.2.2.2.2.1 _ htb_mem
  have hphi_tb : S.phi 1 (S.tB 1) = 0 := by rw [hphi_eq, hZtb, Real.arcsin_zero]
  have hz_tb : (S.zeta 1 (S.tB 1)) 0 = 0 := by rw [hz0Z, hZtb]
  have hrho_tb : S.rho 1 (S.tB 1) = 0 :=
    (h46 (S.tB 1) ⟨(htin_ta.trans (hta_t1.trans ht1_tb)).le, le_rfl⟩).2.2.2.2.2.2.2.1
  have hlog32 : 0 ≤ Real.log (3 / 2) := Real.log_nonneg (by norm_num)
  refine ⟨?_, ?_, hW, fun h2 ↦ absurd h2 (by norm_num), hlam, fun h2 ↦ absurd h2 (by norm_num),
    fun _ ↦ ?_, le_trans hGlo hglo2, le_trans hghi2 hGhi, fun h2 ↦ absurd h2 (by norm_num),
    fun _ ↦ ⟨hglo2, hghi2⟩, hphi_tb, hz_tb, hΩtB, by linarith [hrho_tb], by linarith [hrho_tb]⟩
  · intro t ht
    obtain ⟨hphi, hpsi0, hpsiP, hΘ, hΩ, hp, hg1, hg2⟩ := hsteer t ht
    have := hNσ t hp
    refine ⟨fun h2 ↦ absurd h2 (by norm_num), fun _ ↦ ⟨hphi, hpsi0, hpsiP⟩, hΘ,
      le_trans hGallLo hg1, le_trans hg2 hGallHi, fun h2 ↦ absurd h2 (by norm_num), ?_,
      fun h2 ↦ absurd h2 (by norm_num), fun _ ↦ hΩ⟩
    calc |S.Omega 1 t| ≤ P.cv1 * N P N1 1 * S.Pamp 1 t / S.sigma 0 := hΩ
      _ = P.cv1 * (N P N1 1 * S.Pamp 1 t / S.sigma 0) := by ring
      _ ≤ W.COmHat * (N P N1 1 * S.Pamp 1 t / S.sigma 0) := by gcongr
      _ = W.COmHat * N P N1 1 * S.Pamp 1 t / S.sigma 0 := by ring
  · intro t ht
    have ht' : t ∈ Icc (S.tIn 1) (S.tOne 1) := by
      rcases ht with h | h
      · exact ⟨h.1, h.2.trans hta_t1.le⟩
      · exact ⟨htin_ta.le.trans h.1, h.2⟩
    obtain ⟨heq, hp⟩ := hgb t ht'
    rw [heq]
    have := hNσ t hp
    calc N P N1 1 * S.Pamp 1 t / S.sigma 0 = 1 * (N P N1 1 * S.Pamp 1 t / S.sigma 0) := by ring
      _ ≤ (1 + ε) * (N P N1 1 * S.Pamp 1 t / S.sigma 0) := by gcongr; linarith
      _ = (1 + ε) * N P N1 1 * S.Pamp 1 t / S.sigma 0 := by ring
  · constructor
    · have := mul_le_mul_of_nonneg_right hlamlo hsin.le
      rwa [div_mul_cancel₀ _ hsin.ne'] at this
    · have := mul_le_mul_of_nonneg_right hlamhi hsin.le
      rwa [div_mul_cancel₀ _ hsin.ne'] at this

/-- Lemma S (H4) up to `tIn 2` from Propositions 4.6, 4.7 and 4.12 (f). -/
theorem H4_upTo_two_of_items (W : StageWindows) (P : DesignParams) (ε N1 : ℝ) (k : ℕ → ℕ)
    (S : SkeletonReadout) (hP : P.Admissible) (hN1 : 0 < N1) (hε : 0 ≤ ε)
    (hL : 0 < logGain P N1 k 1)
    (htimes : S.tIn 1 < S.tA 1 ∧ S.tA 1 < S.tOne 1 ∧ S.tOne 1 < S.tB 1 ∧ S.tB 1 = S.tIn 2)
    (hσ0 : 0 < S.sigma 0) (hΓ : 0 < S.Gam P N1 k 1)
    (h46 : ∀ t ∈ Icc (S.tIn 1) (S.tB 1), StageAnalysis.FirstStageFrame P N1 k S t)
    (h47 : StageAnalysis.FirstStageGrowth P N1 k S)
    (h412f : StageAnalysis.FirstStageMasses W P N1 k S) :
    StageAnalysis.CoefficientBoundsUpTo W P ε N1 k S (S.tIn 2) := by
  obtain ⟨htin_ta, hta_t1, ht1_tb, _⟩ := htimes
  intro m hm hpb
  rcases Nat.lt_or_ge m 2 with hm1 | hm2
  swap
  · exact (not_plantedBefore_two S hm2 hpb).elim
  have hm_eq : m = 1 := by omega
  subst hm_eq
  simp only [show (1 : ℕ) - 1 = 0 from rfl]
  have hNpos : (0 : ℝ) < N P N1 1 := hN1
  have hsin : 0 < Real.sin P.sStar :=
    Real.sin_pos_of_pos_of_lt_pi hP.sStar_pos (hP.sStar_lt_one.trans (by cega))
  have hA0 : 0 < P.A0 := lt_of_lt_of_le one_pos hP.one_le_A0
  have hNσ : 0 < N P N1 1 / S.sigma 0 := div_pos hNpos hσ0
  have hG : ∀ t ∈ S.Gwin 1,
      S.acoef P N1 k 1 t = P.A0 * Real.sin P.sStar / N P N1 1 ∧
      S.bcoef P N1 1 t = N P N1 1 * Real.sin P.sStar ∧
      S.acoef P N1 k 1 t * S.bcoef P N1 1 t = S.Gam P N1 k 1 ^ 2 ∧
      Real.sqrt (S.bcoef P N1 1 t / S.acoef P N1 k 1 t) = N P N1 1 / S.sigma 0 ∧
      S.slope 1 t = N P N1 1 / S.sigma 0 ∧ S.Theta 1 t < 0 := by
    intro t ht
    have ht1 : t ∈ Icc (S.tIn 1) (S.tOne 1) := ⟨ht.1, ht.2.trans hta_t1.le⟩
    have htI : t ∈ Icc (S.tIn 1) (S.tB 1) := ⟨ht.1, ht.2.trans (hta_t1.trans ht1_tb).le⟩
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hac, hbc, -, -⟩ := h46 t htI
    obtain ⟨-, -, -, -, hphi, hab, hsq, -, -, -, hslope⟩ := h47.1 t ht1
    refine ⟨hac, by rw [hbc, hphi], hab, hsq, hslope, (growth_Omega P N1 k S hN1 hσ0 h47 ht1).1⟩
  have htin_mem : S.tIn 1 ∈ S.Gwin 1 := ⟨le_rfl, htin_ta.le⟩
  obtain ⟨_, _, -, hsq0, hslope0, hΘ0⟩ := hG _ htin_mem
  have hmem_one : (Window.relTol ε).Mem 1 := by
    change 1 - ε ≤ (1 : ℝ) ∧ (1 : ℝ) ≤ 1 + ε
    constructor <;> linarith
  have htab : S.tA 1 ≤ S.tB 1 := (hta_t1.trans ht1_tb).le
  obtain ⟨hIa, hIb, -, -, hsum⟩ := h412f
  have hIab : IntervalIntegrable (fun t ↦ |S.ahat P N1 k 1 t| + |S.bhat 1 t|) volume
      (S.tA 1) (S.tB 1) :=
    hIa.add hIb
  refine ⟨?_, ?_, ?_, ?_, fun _ ↦ hsq0.symm, ?_, ?_, fun hp2 ↦
      (not_plantedBefore_two S le_rfl hp2).elim⟩
  · intro t ht
    obtain ⟨ha, hb, hab, hsq, hslope, _⟩ := hG t ht
    have hapos : 0 < S.acoef P N1 k 1 t := by rw [ha]; exact div_pos (mul_pos hA0 hsin) hNpos
    have hbpos : 0 < S.bcoef P N1 1 t := by rw [hb]; exact mul_pos hNpos hsin
    have hsqrt : Real.sqrt (S.acoef P N1 k 1 t * S.bcoef P N1 1 t) = S.Gam P N1 k 1 := by
      rw [hab, Real.sqrt_sq hΓ.le]
    refine ⟨hapos, hbpos, ?_, ?_, ?_, ⟨0, 0, ?_, ?_, ?_, fun _ ↦ ⟨rfl, rfl⟩⟩⟩
    · change (1 - ε) * S.Gam P N1 k 1 ≤ Real.sqrt (S.acoef P N1 k 1 t * S.bcoef P N1 1 t) ∧
        Real.sqrt (S.acoef P N1 k 1 t * S.bcoef P N1 1 t) ≤ (1 + ε) * S.Gam P N1 k 1
      rw [hsqrt]
      constructor <;> nlinarith
    · rw [hslope, hsq, div_self hNσ.ne']
      exact hmem_one
    · rw [hsq, div_self hNσ.ne']
      exact hmem_one
    · exact (hasDerivWithinAt_const t (S.Gwin 1) (P.A0 * Real.sin P.sStar / N P N1 1)).congr
        (fun u hu ↦ (hG u hu).1) ha
    · exact (hasDerivWithinAt_const t (S.Gwin 1) (N P N1 1 * Real.sin P.sStar)).congr
        (fun u hu ↦ (hG u hu).2.1) hb
    · rw [zero_div, zero_div, abs_zero, add_zero]
      exact div_nonneg (mul_nonneg hε hΓ.le) hL.le
  · rw [h47.2.1, add_sub_cancel_left]
    calc logGain P N1 k 1 / S.Gam P N1 k 1 = 1 * (logGain P N1 k 1 / S.Gam P N1 k 1) := by ring
      _ ≤ (1 + ε) * (logGain P N1 k 1 / S.Gam P N1 k 1) := by gcongr; linarith
      _ = (1 + ε) * logGain P N1 k 1 / S.Gam P N1 k 1 := by ring
  · rw [hsq0]
    have h := hslope0
    unfold SkeletonReadout.slope at h
    rw [div_eq_iff hΘ0.ne] at h
    exact h
  · rw [hsq0, div_self hNσ.ne']
    exact hmem_one
  · exact (intervalIntegrable_iff_integrableOn_Icc_of_le htab).1 hIab
  · rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le htab]
    exact hsum

/-- The thresholds of the protocol are nonnegative. -/
theorem th_nonneg (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) :
    (Protocol.protocolData W.CS P N1 k).th.Nonneg :=
  Protocol.thresholdsOfRecord_nonneg

/-- `rot` is smooth in the angle. -/
private theorem contDiff_rot : ContDiff ℝ ∞ Mat2.rot := by
  rw [contDiff_clm_apply_iff]
  intro v
  have h : (fun θ ↦ Mat2.rot θ v) = fun θ ↦
      (Real.cos θ * v 0 - Real.sin θ * v 1) • (e 0 : R2) +
        (Real.sin θ * v 0 + Real.cos θ * v 1) • (e 1 : R2) :=
    funext fun θ ↦ Stage1SteerSet.rot_apply_eq θ v
  rw [h]
  fun_prop

/-- From the conclusions of the first stage, its field and its trajectory are smooth. -/
private theorem traj_contDiffOn (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    {D : Protocol.StageSetup.StageRunData 0} (hP : P.Admissible) (hN1 : N1 ≠ 0)
    (h : Protocol.StageSetup.StageConclusions (Protocol.protocolData W.CS P N1 k).pr
      (Protocol.protocolData W.CS P N1 k).th
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0) D) :
    ContDiffOn ℝ ∞ (fun p : ℝ × StageState 1 ↦
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).fieldAt
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th
          ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).lam
            (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th) p.1 p.2)
          (Regularity.W (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).P
            (Protocol.protocolData W.CS P N1 k).th) ∧
      ContDiffOn ℝ ∞ ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).traj
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)
        (Icc (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).tin
          ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).tb
            (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)) := by
  have hth : (Protocol.protocolData W.CS P N1 k).th.Nonneg := th_nonneg W P N1 k
  have hpf : Regularity.ProfileFacts (Protocol.protocolData W.CS P N1 k).pr :=
    Protocol.profileFacts_of_admissible hP
  have hN : ∀ i : Fin 1, (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).P.Nlay
      i ≠ 0 := by
    intro i
    rw [Fin.fin_one_eq_zero i, (Stage1Run.P0_facts W P N1 k).2.1]
    exact hN1
  have hf :=
    Regularity.contDiffOn_field
        (P := (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).P)
        (th := (Protocol.protocolData W.CS P N1 k).th)
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).clock
    ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).frozenAt
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).lam
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)) hth
      hpf.eta_smooth hpf.eta2_smooth hN
  refine ⟨hf, (traj_solves h).contDiffOn (hf.mono fun p hp ↦ Regularity.mem_W.2 hp.2)⟩

/-- The angle, its rate and the amplitudes of the first trajectory are smooth on the stage
window. -/
private theorem components_contDiffOn (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    {D : Protocol.StageSetup.StageRunData 0} (hP : P.Admissible) (hN1 : N1 ≠ 0)
    (h : Protocol.StageSetup.StageConclusions (Protocol.protocolData W.CS P N1 k).pr
      (Protocol.protocolData W.CS P N1 k).th
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0) D) :
    ContDiffOn ℝ ∞ (fun t ↦
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).traj
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th t).Theta 0)
      (Icc (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).tin
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).tb
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)) ∧
    ContDiffOn ℝ ∞ (fun t ↦
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).traj
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th t).Omega 0)
      (Icc (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).tin
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).tb
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)) ∧
    ContDiffOn ℝ ∞ (fun t ↦
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).traj
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th t).psi)
      (Icc (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).tin
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).tb
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)) ∧
    ContDiffOn ℝ ∞ (fun t ↦
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).fieldAt
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).lam
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th) t
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).traj
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th t)).psi)
          (Icc (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).tin
            ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).tb
              (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)) := by
  obtain ⟨hf, hx⟩ := traj_contDiffOn W P N1 k hP hN1 h
  have hgraph : ContDiffOn ℝ ∞ (fun t ↦
      (t, (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).traj
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th t))
      (Icc (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).tin
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).tb
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)) :=
    contDiffOn_id.prodMk hx
  have hmaps : MapsTo (fun t ↦
      (t, (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).traj
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th t))
      (Icc (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).tin
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).tb
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th))
      (Regularity.W (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).P
        (Protocol.protocolData W.CS P N1 k).th) :=
    fun t ht ↦ Regularity.mem_W.2 ((traj_solves h).mem t ht)
  refine ⟨(Regularity.contDiff_Theta 0).comp_contDiffOn hgraph,
    (Regularity.contDiff_Omega 0).comp_contDiffOn hgraph,
    Regularity.contDiff_psi.comp_contDiffOn hgraph, ?_⟩
  have hcomp := hf.comp hgraph hmaps
  exact contDiff_fst.comp_contDiffOn hcomp

/-- A function that is zero before `c` and equals a smooth `g` after `a < c` is smooth on
`[0, T)`. -/
private theorem contDiffOn_Ico_glue {f g : ℝ → ℝ} {a c T : ℝ} (ha : 0 ≤ a) (hac : a < c)
    (hzero : ∀ t ∈ Ico 0 T, t < c → f t = 0) (hg : ContDiffOn ℝ ∞ g (Icc a T))
    (hfg : ∀ t ∈ Ico 0 T, a < t → f t = g t) : ContDiffOn ℝ ∞ f (Ico 0 T) := by
  have _ := ha
  intro x hx
  by_cases hxc : x < c
  · have hev : f =ᶠ[nhdsWithin x (Ico 0 T)] (fun _ ↦ (0 : ℝ)) :=
      Filter.eventuallyEq_of_mem (inter_mem_nhdsWithin _ (Iio_mem_nhds hxc))
        (fun y hy ↦ hzero y hy.1 hy.2)
    exact contDiffWithinAt_const.congr_of_eventuallyEq hev (hzero x hx hxc)
  · have hxa : a < x := hac.trans_le (not_lt.1 hxc)
    have h1 : ContDiffWithinAt ℝ ∞ g (Icc a T) x := hg x ⟨hxa.le, hx.2.le⟩
    have hmem : Icc a T ∈ nhdsWithin x (Ico 0 T) :=
      Filter.mem_of_superset (inter_mem_nhdsWithin _ (Ioi_mem_nhds hxa))
        (fun y hy ↦ ⟨le_of_lt hy.2, hy.1.2.le⟩)
    have h2 := h1.mono_of_mem_nhdsWithin hmem
    have hev : f =ᶠ[nhdsWithin x (Ico 0 T)] g :=
      Filter.eventuallyEq_of_mem (inter_mem_nhdsWithin _ (Ioi_mem_nhds hxa))
        (fun y hy ↦ hfg y hy.1 hy.2)
    exact h2.congr_of_eventuallyEq hev (hfg x hx hxa)

/-- The same gluing for derivatives within `[0, T)`. -/
private theorem hasDerivWithinAt_Ico_glue {f g fd : ℝ → ℝ} {a c T : ℝ} (hac : a < c)
    (hzero : ∀ t ∈ Ico 0 T, t < c → f t = 0) (hfd0 : ∀ t ∈ Ico 0 T, t < c → fd t = 0)
    (hg : ∀ t ∈ Ioo a T, HasDerivAt g (fd t) t) (hfg : ∀ t ∈ Ico 0 T, a < t → f t = g t) :
    ∀ t ∈ Ico 0 T, HasDerivWithinAt f (fd t) (Ico 0 T) t := by
  intro x hx
  by_cases hxc : x < c
  · have hev : f =ᶠ[nhdsWithin x (Ico 0 T)] (fun _ ↦ (0 : ℝ)) :=
      Filter.eventuallyEq_of_mem (inter_mem_nhdsWithin _ (Iio_mem_nhds hxc))
        (fun y hy ↦ hzero y hy.1 hy.2)
    rw [hfd0 x hx hxc]
    exact (hasDerivWithinAt_const x (Ico 0 T) (0 : ℝ)).congr_of_eventuallyEq hev (hzero x hx hxc)
  · have hxa : a < x := hac.trans_le (not_lt.1 hxc)
    have h1 : HasDerivAt g (fd x) x := hg x ⟨hxa, hx.2⟩
    have hev : f =ᶠ[nhdsWithin x (Ico 0 T)] g :=
      Filter.eventuallyEq_of_mem (inter_mem_nhdsWithin _ (Ioo_mem_nhds hxa hx.2))
        (fun y hy ↦ hfg y hy.1 hy.2.1)
    exact h1.hasDerivWithinAt.congr_of_eventuallyEq hev (hfg x hx hxa)

/-- The readout times of the first stage: `tIn 1 = 1`, `tIn 2 = tB 0`, and the hit, blend and steer
times and `T*` are those of the protocol. -/
theorem reading_facts (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (hidx0 : ∀ t, Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) 0 ≤ t →
      t < Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) 0 →
      Protocol.Readout.stageIndex (Protocol.protocolData W.CS P N1 k) t = 0) :
    (∀ t ∈ Ico (Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) 0) (Protocol.Readout.tB
      (Protocol.protocolData W.CS P N1 k) 0),
      (Protocol.readout W P N1 k).psi t =
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).traj
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th t).psi ∧
      (Protocol.readout W P N1 k).Theta 1 t =
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).traj
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th t).Theta 0 ∧
      (Protocol.readout W P N1 k).Omega 1 t =
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).traj
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th t).Omega 0 ∧
      (Protocol.readout W P N1 k).psidot t =
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).fieldAt
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th
          ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).lam
            (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th) t
          ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).traj
            (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th t)).psi) ∧
    (∀ t < 1, (Protocol.readout W P N1 k).psi t = 0 ∧ (Protocol.readout W P N1 k).psidot t = 0) ∧
    (Protocol.readout W P N1 k).tIn 1 = 1 ∧
    Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) 0 = 1 ∧
    (Protocol.readout W P N1 k).tIn 2 = Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) 0 ∧
    (Protocol.readout W P N1 k).tA 1 = Protocol.Readout.tA (Protocol.protocolData W.CS P N1 k) 0 ∧
    (Protocol.readout W P N1 k).tOne 1 =
      Protocol.Readout.tOne (Protocol.protocolData W.CS P N1 k) 0 ∧
      (Protocol.readout W P N1 k).tB 1 = Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) 0 ∧
    (Protocol.readout W P N1 k).Tstar =
      Protocol.Readout.Tstar (Protocol.protocolData W.CS P N1 k) := by
  obtain ⟨_, -, -, -, -, etraj, -⟩ := Bridge.stage_times_eq (Protocol.protocolData W.CS P N1 k) 0
  have hH0 : (Protocol.protocolData W.CS P N1 k).H0.tin = 1 := rfl
  have hT0 : Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) 0 = 1 := rfl
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_, Bridge.readout_tIn_one W P N1 k, hT0,
    by rw [Bridge.readout_tIn_succ, Protocol.tIn_succ], Bridge.readout_tA_succ W P N1 k 0,
    Bridge.readout_tOne_succ W P N1 k 0, Bridge.readout_tB_succ W P N1 k 0, rfl⟩
  · have hidx := hidx0 t ht.1 ht.2
    have hge : (Protocol.protocolData W.CS P N1 k).H0.tin ≤ t := by rw [hH0, ← hT0]; exact ht.1
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← etraj]; exact Bridge.readout_psi_eq W P N1 k hge hidx
    · rw [← etraj]; exact Bridge.readout_Theta_eq W P N1 k hidx (0 : Fin 1)
    · rw [← etraj]; exact Bridge.readout_Omega_eq W P N1 k hidx (0 : Fin 1)
    · rw [← etraj]; exact Bridge.readout_psidot_eq W P N1 k hge hidx
  · have hlt : t < (Protocol.protocolData W.CS P N1 k).H0.tin := by rw [hH0]; exact ht
    exact ⟨Bridge.readout_psi_eq_of_lt W P N1 k hlt, Bridge.readout_psidot_eq_of_lt W P N1 k hlt⟩

/-- The readout angle has derivative `psidot` within `[0, tB 0)`, `psidot` is smooth there, `psi`
vanishes up to the first blend end, and `tA 0 > 1`. -/
private theorem psi_facts (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    {D : Protocol.StageSetup.StageRunData 0} (hP : P.Admissible) (hN1 : N1 ≠ 0)
    (hidx0 : ∀ t, Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) 0 ≤ t →
      t < Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) 0 →
      Protocol.Readout.stageIndex (Protocol.protocolData W.CS P N1 k) t = 0)
    (h : Protocol.StageSetup.StageConclusions (Protocol.protocolData W.CS P N1 k).pr
      (Protocol.protocolData W.CS P N1 k).th
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0) D)
    (h47 : StageAnalysis.FirstStageGrowth P N1 k (Protocol.readout W P N1 k)) :
    ContDiffOn ℝ ∞ (Protocol.readout W P N1 k).psi
      (Ico 0 (Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) 0)) ∧
    (∀ t ∈ Ico 0 (Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) 0),
      HasDerivWithinAt (Protocol.readout W P N1 k).psi ((Protocol.readout W P N1 k).psidot t)
        (Ico 0 (Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) 0)) t) ∧
    ContDiffOn ℝ ∞ (Protocol.readout W P N1 k).psidot
      (Ico 0 (Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) 0)) ∧
    (∀ t, t ≤ Protocol.Readout.tOne (Protocol.protocolData W.CS P N1 k) 0 → 0 ≤ t →
      (Protocol.readout W P N1 k).psi t = 0 ∧ (Protocol.readout W P N1 k).psidot t = 0) ∧
    1 < Protocol.Readout.tA (Protocol.protocolData W.CS P N1 k) 0 := by
  obtain ⟨hwin, hearly, hT1, hT0, _, _, hTO, _, _⟩ := reading_facts W P N1 k hidx0
  obtain ⟨htin_ta, hta_t1, _, -⟩ := BaseCase.firstStage_times W P N1 k hP h
  obtain ⟨etIn, -, -, etB, -, -, -⟩ := Bridge.stage_times_eq (Protocol.protocolData W.CS P N1 k) 0
  obtain ⟨-, -, hψs, hψds⟩ := components_contDiffOn W P N1 k hP hN1 h
  have hzero : ∀ t, t ≤ Protocol.Readout.tOne (Protocol.protocolData W.CS P N1 k) 0 → 0 ≤ t →
      (Protocol.readout W P N1 k).psi t = 0 ∧ (Protocol.readout W P N1 k).psidot t = 0 := by
    intro t ht _
    rcases lt_or_ge t 1 with hlt | hge
    · exact hearly t hlt
    · obtain ⟨-, -, hpd, hps, -⟩ := h47.1 t ⟨by rw [hT1]; exact hge, by rw [hTO]; exact ht⟩
      exact ⟨hps, hpd⟩
  have hsol := traj_solves h
  have h1ta : (1 : ℝ) < Protocol.Readout.tA (Protocol.protocolData W.CS P N1 k) 0 := hT0 ▸ htin_ta
  have hIcc : Icc (1 : ℝ) (Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) 0) =
      Icc (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).tin
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).tb
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th) := by
    rfl
  refine ⟨?_, ?_, ?_, hzero, h1ta⟩
  · refine contDiffOn_Ico_glue (a := 1)
        (c := Protocol.Readout.tOne (Protocol.protocolData W.CS P N1 k) 0)
      (g := fun t ↦
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).traj
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th t).psi)
        zero_le_one
      (h1ta.trans hta_t1) (fun t ht htc ↦ (hzero t htc.le ht.1).1) ?_ ?_
    · rw [hIcc]; exact hψs
    · intro t ht h1t
      exact (hwin t ⟨by rw [hT0]; exact h1t.le, ht.2⟩).1
  · refine hasDerivWithinAt_Ico_glue (a := 1)
        (c := Protocol.Readout.tOne (Protocol.protocolData W.CS P N1 k) 0)
      (g := fun t ↦
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).traj
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th t).psi)
        (h1ta.trans hta_t1)
      (fun t ht htc ↦ (hzero t htc.le ht.1).1) (fun t ht htc ↦ (hzero t htc.le ht.1).2) ?_ ?_
    · intro t ht
      have ht' : t ∈ Ioo (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).tin
          ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).tb
            (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th) :=
        ⟨by rw [← etIn, hT0]; exact ht.1, by rw [← etB]; exact ht.2⟩
      have hd := StageState.hasDerivAt_psi (hsol.derivAt t ht')
      rw [(hwin t ⟨by rw [hT0]; exact ht.1.le, ht.2⟩).2.2.2]
      exact hd
    · intro t ht h1t
      exact (hwin t ⟨by rw [hT0]; exact h1t.le, ht.2⟩).1
  · refine contDiffOn_Ico_glue (a := 1)
        (c := Protocol.Readout.tOne (Protocol.protocolData W.CS P N1 k) 0)
      (g := fun t ↦
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).fieldAt
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th
          ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).lam
            (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th) t
          ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).traj
            (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th t)).psi)
      zero_le_one (h1ta.trans hta_t1) (fun t ht htc ↦ (hzero t htc.le ht.1).2) ?_ ?_
    · rw [hIcc]; exact hψds
    · intro t ht h1t
      exact (hwin t ⟨by rw [hT0]; exact h1t.le, ht.2⟩).2.2.2

/-- Lemma S (a) up to `tIn 2`. -/
theorem a_upTo_two_of_conclusions (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    {D : Protocol.StageSetup.StageRunData 0} (hP : P.Admissible) (hN1 : N1 ≠ 0)
    (hidx0 : ∀ t, Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) 0 ≤ t →
      t < Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) 0 →
      Protocol.Readout.stageIndex (Protocol.protocolData W.CS P N1 k) t = 0)
    (h : Protocol.StageSetup.StageConclusions (Protocol.protocolData W.CS P N1 k).pr
      (Protocol.protocolData W.CS P N1 k).th
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0) D)
    (h47 : StageAnalysis.FirstStageGrowth P N1 k (Protocol.readout W P N1 k)) :
    StageAnalysis.StirringAngleSmoothUpTo (Protocol.readout W P N1 k)
        ((Protocol.readout W P N1 k).tIn 2) := by
  obtain ⟨-, -, _, _, hT2, _, hTO, _, _⟩ := reading_facts W P N1 k hidx0
  obtain ⟨-, hta_t1, -, -⟩ := BaseCase.firstStage_times W P N1 k hP h
  obtain ⟨key1, key2, -, hzero, h1ta⟩ := psi_facts W P N1 k hP hN1 hidx0 h h47
  unfold StageAnalysis.StirringAngleSmoothUpTo
  rw [hTO, hT2]
  refine ⟨key1, key2, by linarith [h1ta, hta_t1], ?_⟩
  intro t ht
  exact (hzero t ht.2 ht.1).1

/-- Lemma S (J) up to `tIn 2`. -/
theorem J_upTo_two_of_conclusions (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    {D : Protocol.StageSetup.StageRunData 0} (hP : P.Admissible) (hN1 : 0 < N1)
    (hidx0 : ∀ t, Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) 0 ≤ t →
      t < Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) 0 →
      Protocol.Readout.stageIndex (Protocol.protocolData W.CS P N1 k) t = 0)
    (h : Protocol.StageSetup.StageConclusions (Protocol.protocolData W.CS P N1 k).pr
      (Protocol.protocolData W.CS P N1 k).th
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0) D)
    (h46 : ∀ t ∈ Icc ((Protocol.readout W P N1 k).tIn 1) ((Protocol.readout W P N1 k).tB 1),
      StageAnalysis.FirstStageFrame P N1 k (Protocol.readout W P N1 k) t)
    (h47 : StageAnalysis.FirstStageGrowth P N1 k (Protocol.readout W P N1 k)) :
    StageAnalysis.JunctionRegularityUpTo P N1 k (Protocol.readout W P N1 k)
        ((Protocol.readout W P N1 k).tIn 2) := by
  obtain ⟨hwin, -, hT1, hT0, hT2, hTA, hTO, hTB, _⟩ := reading_facts W P N1 k hidx0
  obtain ⟨_, hta_t1, _, hΓeq⟩ := BaseCase.firstStage_times W P N1 k hP h
  obtain ⟨etIn, -, -, etB, -, -, -⟩ := Bridge.stage_times_eq (Protocol.protocolData W.CS P N1 k) 0
  obtain ⟨hΘs, hΩs, -, -⟩ := components_contDiffOn W P N1 k hP hN1.ne' h
  obtain ⟨hψ, -, hpsidot, -, h1ta⟩ := psi_facts W P N1 k hP hN1.ne' hidx0 h h47
  rw [← hT2] at hψ hpsidot
  have hIcc : Icc (1 : ℝ) (Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) 0) =
      Icc (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).tin
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).tb
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th) := by
    rfl
  have hMoo : Ioo 0 ((Protocol.readout W P N1 k).tIn 2) ⊆
      Ico 0 ((Protocol.readout W P N1 k).tIn 2) := fun t ht ↦ ⟨ht.1.le, ht.2⟩
  have hwinI : ∀ t ∈ Ico ((Protocol.readout W P N1 k).tIn 1) ((Protocol.readout W P N1 k).tIn 2),
      t ∈ Icc ((Protocol.readout W P N1 k).tIn 1) ((Protocol.readout W P N1 k).tB 1) ∧
      t ∈ Ico (Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) 0)
        (Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) 0) := by
    grind
  have hψI : ContDiffOn ℝ ∞ (Protocol.readout W P N1 k).psi
      (Ico ((Protocol.readout W P N1 k).tIn 1) ((Protocol.readout W P N1 k).tIn 2)) :=
    hψ.mono (fun t ht ↦ ⟨le_trans zero_le_one (hT1 ▸ ht.1), ht.2⟩)
  have hsubI : Ico ((Protocol.readout W P N1 k).tIn 1) ((Protocol.readout W P N1 k).tIn 2) ⊆
      Icc (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).tin
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).tb
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th) := by
    grind
  have hσ0pos : 0 < P.sigma0 := by
    unfold DesignParams.sigma0
    exact Real.sqrt_pos.2 (lt_of_lt_of_le one_pos hP.one_le_A0)
  have hsin : 0 < Real.sin P.sStar :=
    Real.sin_pos_of_pos_of_lt_pi hP.sStar_pos (hP.sStar_lt_one.trans (by cega))
  have hΓ : 0 < (Protocol.readout W P N1 k).Gam P N1 k 1 := by
    rw [ReadoutDict.readout_Gam_succ W P N1 k 0, hΓeq]
    exact mul_pos hσ0pos hsin
  have hseed : 0 < -thetaSeed P N1 k 1 := by
    unfold thetaSeed
    rw [neg_neg]
    exact Real.rpow_pos_of_pos hN1 _
  unfold StageAnalysis.JunctionRegularityUpTo
  refine ⟨?_, hpsidot, ?_, ?_⟩
  · intro j hj hpb
    rcases Nat.lt_or_ge j 2 with hj1 | hj2
    swap
    · exact (not_plantedBefore_two _ hj2 hpb).elim
    have hj_eq : j = 1 := by omega
    subst hj_eq
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (contDiff_rot.comp_contDiffOn hψI).congr (fun t ht ↦ (h46 t (hwinI t ht).1).1)
    · exact (contDiff_rot.comp_contDiffOn hψI.neg).congr
        (fun t ht ↦ (h46 t (hwinI t ht).1).2.1)
    · exact (Mat2.contDiff_unitAt.comp_contDiffOn (contDiffOn_const.sub hψI)).congr
        (fun t ht ↦ (h46 t (hwinI t ht).1).2.2.2.2.2.1)
    · exact (contDiffOn_const.sub hψI).congr
        (fun t ht ↦ (h46 t (hwinI t ht).1).2.2.2.2.2.2.2.2.1)
    · exact (hΘs.mono hsubI).congr (fun t ht ↦ (hwin t (hwinI t ht).2).2.1)
    · exact (hΩs.mono hsubI).congr (fun t ht ↦ (hwin t (hwinI t ht).2).2.2.1)
  · intro m hm hpb
    rcases Nat.lt_or_ge m 2 with hm1 | hm2
    swap
    · exact (not_plantedBefore_two _ hm2 hpb).elim
    have hm_eq : m = 1 := by omega
    subst hm_eq
    refine ⟨?_, ?_⟩
    · have hD : ContDiffOn ℝ ∞ (fun t ↦ (Protocol.readout W P N1 k).psidot t • Mat2.rotGen)
          (Ioo 0 ((Protocol.readout W P N1 k).tIn 2)) :=
        (hpsidot.mono hMoo).smul contDiffOn_const
      refine hD.congr (fun t _ ↦ ?_)
      unfold SkeletonReadout.Dbelow
      rw [Finset.Ico_self, Finset.sum_empty, add_zero]
    · have hG : ContDiffOn ℝ ∞ (fun t ↦
          -((1 * P.A0) • Mat2.unitAt (-((Protocol.readout W P N1 k).psi t))))
          (Ioo 0 ((Protocol.readout W P N1 k).tIn 2)) :=
        ((Mat2.contDiff_unitAt.comp_contDiffOn ((hψ.mono hMoo).neg)).const_smul (1 * P.A0)).neg
      refine hG.congr (fun t _ ↦ ?_)
      unfold SkeletonReadout.Gbelow SkeletonReadout.ramp SkeletonReadout.Aamp SkeletonReadout.ehat
      rw [Finset.sum_range_one, ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl]
  · intro m hm hpb
    rcases Nat.lt_or_ge m 2 with hm1 | hm2
    swap
    · exact (not_plantedBefore_two _ hm2 hpb).elim
    have hm_eq : m = 1 := by omega
    subst hm_eq
    obtain ⟨hform_win, _, hPtA, -, -, -⟩ := h47
    have hform : ∀ t ∈ Icc ((Protocol.readout W P N1 k).tIn 1) ((Protocol.readout W P N1 k).tOne 1),
        (Protocol.readout W P N1 k).Pamp 1 t =
        -thetaSeed P N1 k 1 * Real.exp ((Protocol.readout W P N1 k).Gam P N1 k 1 *
          (t - (Protocol.readout W P N1 k).tIn 1)) :=
      fun t ht ↦ (hform_win t ht).2.2.2.2.2.2.2.2.2.1
    have htA_mem : (Protocol.readout W P N1 k).tA 1 ∈
        Icc ((Protocol.readout W P N1 k).tIn 1) ((Protocol.readout W P N1 k).tOne 1) := by
      grind
    refine ⟨?_, hPtA, ?_⟩
    · intro t ht
      rw [← hPtA, hform t ⟨ht.1, ht.2.le.trans htA_mem.2⟩, hform _ htA_mem]
      have :
          Real.exp ((Protocol.readout W P N1 k).Gam P N1 k 1 *
            (t - (Protocol.readout W P N1 k).tIn 1)) <
          Real.exp ((Protocol.readout W P N1 k).Gam P N1 k 1 *
            ((Protocol.readout W P N1 k).tA 1 - (Protocol.readout W P N1 k).tIn 1)) :=
        Real.exp_lt_exp.2 (mul_lt_mul_of_pos_left (by linarith [ht.2]) hΓ)
      exact mul_lt_mul_of_pos_left this hseed
    · refine ⟨(Protocol.readout W P N1 k).Gam P N1 k 1 * (-thetaSeed P N1 k 1 *
        Real.exp ((Protocol.readout W P N1 k).Gam P N1 k 1 *
          ((Protocol.readout W P N1 k).tA 1 - (Protocol.readout W P N1 k).tIn 1))),
          by positivity, ?_⟩
      have hF : HasDerivAt (fun t ↦ -thetaSeed P N1 k 1 *
          Real.exp ((Protocol.readout W P N1 k).Gam P N1 k 1 *
            (t - (Protocol.readout W P N1 k).tIn 1)))
          (-thetaSeed P N1 k 1 *
            (Real.exp ((Protocol.readout W P N1 k).Gam P N1 k 1 *
              ((Protocol.readout W P N1 k).tA 1 - (Protocol.readout W P N1 k).tIn 1)) *
            ((Protocol.readout W P N1 k).Gam P N1 k 1 * 1))) ((Protocol.readout W P N1 k).tA 1) :=
        ((((hasDerivAt_id _).sub_const _).const_mul _).exp).const_mul _
      have hev : (Protocol.readout W P N1 k).Pamp 1 =ᶠ[nhds ((Protocol.readout W P N1 k).tA 1)]
          (fun t ↦ -thetaSeed P N1 k 1 *
          Real.exp ((Protocol.readout W P N1 k).Gam P N1 k 1 *
            (t - (Protocol.readout W P N1 k).tIn 1))) := by
        refine Filter.eventuallyEq_of_mem (Ioo_mem_nhds (a := (Protocol.readout W P N1 k).tIn 1)
            (b := (Protocol.readout W P N1 k).tOne 1) ?_ ?_)
          (fun t ht ↦ hform t ⟨ht.1.le, ht.2.le⟩)
        · rw [hT1, hTA]; exact h1ta
        · rw [hTA, hTO]; exact hta_t1
      have hd := (hF.congr_of_eventuallyEq hev).hasDerivWithinAt
        (s := Ico ((Protocol.readout W P N1 k).tIn 1) ((Protocol.readout W P N1 k).tIn 2))
      refine hd.congr_deriv ?_
      ring

end Stage1UpToB
end StageAux
end Skeleton
end AffineCore
