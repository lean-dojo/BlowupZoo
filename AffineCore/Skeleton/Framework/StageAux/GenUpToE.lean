/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Statement.StageAnalysis.Induction
import AffineCore.Skeleton.Framework.StageAux.GenUpToB
import AffineCore.Skeleton.Framework.StageAux.UpToGlue
import AffineCore.Skeleton.Framework.StageAux.Stage1Standing
import AffineCore.Skeleton.Statement.StageAnalysis.Closure
public import AffineCore.Skeleton.Leaves.R05Export
import AffineCore.Skeleton.Framework.StageAnalysis.SchedFacets
import AffineCore.Skeleton.Framework.StageAux.CloseInstancesB
import AffineCore.Skeleton.Framework.StageAux.CloseTimes
import AffineCore.Skeleton.Framework.ReadoutDict
import AffineCore.Skeleton.Framework.StageAux.GenUpToWf
import CAS.Continuum.Interval.Inclusion.Elementary
import CAS.ExactTactic
import CAS.Tactic.BoxInequality
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.Real.Pi.Bounds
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
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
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
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Presheaf
import CAS.CEGA -- shake: keep (cas box route for the bounded sStar cubic)

/-!
# Lemma S (e) across a generic stage

Part (e) of Lemma S collects the angle facts: the first tilt is `s*`, the relative tilts of later
layers lie between `(2/3 - ε) s` and `(1 + ε) s`, all tilts stay within `ε` of each other, `ψ` stays
in its windows and `|psidot| ≤ Cpsi`, and the growth rates `calG` and the `ρ` are bounded. Its
induction form `AngleBoundsUpTo` extends across stage `j + 1` from the clauses of the new layer
(`e_upTo_extend`), which come from the hold steps `HoldOlderLayers`, `HoldAngles` and `HoldLengths`
(`e_upTo_of_steps`). For leaf data in standing this gives `e_continue`, and the export leaf
`GenExportAngleBounds` follows from the inputs `EInputs` (`head_e_of_inputs`, `e_rec`).
-/

public section

noncomputable section

open Set


namespace AffineCore
namespace Skeleton
namespace StageAux
namespace GenUpToE

open StageAnalysis GenUpToB

/-- A time cannot lie in `[tIn l, T₀)` when `tIn l = T₀`. -/
private theorem not_old_of_new {S : SkeletonReadout} {T₀ t : ℝ} {l : ℕ} (hl : S.tIn l = T₀)
    (ht : t ∈ Ico (S.tIn l) T₀) : False := by grind

/-- Extends `AngleBoundsUpTo` from `tIn (j + 1)` to `tB (j + 1)` from the clauses of part (e) for
the new layer on its window, for `ε ≤ 1`. -/
private theorem e_upTo_extend {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} (j : ℕ) (hchain : PlantedBefore S (S.tIn (j + 1)) j)
    (hnondeg : S.tIn (j + 1) < S.tB (j + 1)) (hnext : S.tB (j + 1) ≤ S.tIn (j + 2))
    (hs : 0 < P.sStar)
    (hpsiPlus : (1 + ε) * P.sStar ≤ P.psiPlus)
    (hprev : AngleBoundsUpTo W P ε N1 k S (S.tIn (j + 1)))
    (n1 : ∀ t, S.tIn (j + 1) ≤ t → t < S.tB (j + 1) → S.thetaPair 0 1 t = P.sStar)
    (n2 : ∀ l : ℕ, 2 ≤ l → l ≤ j + 1 → ∀ t, S.tIn (j + 1) ≤ t → t < S.tB (j + 1) →
      W.cvth * S.sTilt P N1 k l ≤ S.vartheta l t ∧ S.vartheta l t ≤ W.Cvth * S.sTilt P N1 k l ∧
      (2 / 3 - ε) * S.sTilt P N1 k l ≤ S.vartheta l t ∧
      S.vartheta l t ≤ (1 + ε) * S.sTilt P N1 k l ∧
      0 < S.vartheta l t ∧ S.vartheta l t < Real.pi)
    (n3 : ∀ i l : ℕ, 1 ≤ i → i ≤ j + 1 → 1 ≤ l → l ≤ j + 1 → ∀ t, S.tIn (j + 1) ≤ t →
      t < S.tB (j + 1) → |S.phi i t - S.phi l t| ≤ ε)
    (n4 : ∀ l : ℕ, 1 ≤ l → l ≤ j + 1 → ∀ t, S.tIn (j + 1) ≤ t → t < S.tB (j + 1) →
      P.sStar ≤ S.thetaPair 0 l t ∧ S.thetaPair 0 l t ≤ (1 + ε) * P.sStar)
    (n5 : ∀ t, S.tIn (j + 1) ≤ t → t < S.tB (j + 1) →
      (1 - ε) * P.sStar ≤ S.psi t ∧ S.psi t ≤ (1 + ε) * P.sStar)
    (n9 : j = 1 → ∀ t ∈ Icc (S.tB 1) (S.tOne 2), S.psi t = P.sStar)
    (n10 : ∀ t, S.tIn (j + 1) ≤ t → t < S.tB (j + 1) → |S.psidot t| ≤ P.Cpsi)
    (n11 : ∀ q : ℕ, 1 ≤ q → q ≤ j + 1 → ∀ t, S.tIn (j + 1) ≤ t → t < S.tB (j + 1) →
      0 < S.calG P N1 k q t ∧ S.calG P N1 k q t ≤ (1 + ε) * (S.sigma (q - 1) * S.Gam P N1 k q) ∧
      (q = 1 → S.calG P N1 k q t = S.sigma 0 * S.Gam P N1 k 1) ∧
      |S.rho q t| ≤ max W.rhoMinus W.rhoPlus)
    (hε1 : ε ≤ 1) :
    AngleBoundsUpTo W P ε N1 k S (S.tB (j + 1)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := hprev
  have hguard : ∀ m, PlantedBefore S (S.tB (j + 1)) m → m ≤ j + 1 :=
    fun m hm ↦ (plantedBefore_tB_iff S j hchain hnondeg hnext m).1 hm
  have hold : ∀ m, m ≤ j + 1 → m ≠ j + 1 → PlantedBefore S (S.tIn (j + 1)) m :=
    fun m hm hne ↦ plantedBefore_of_le hchain (by omega)
  have hpsi_new : ∀ t, S.tIn (j + 1) ≤ t → t < S.tB (j + 1) →
      |S.psi t| ≤ P.psiPlus ∧ 0 ≤ S.psi t ∧ S.psi t ≤ P.psiPlus := by
    intro t ht0 ht1
    obtain ⟨hlo, hhi⟩ := n5 t ht0 ht1
    have h0 : 0 ≤ S.psi t := le_trans (by nlinarith) hlo
    exact ⟨by rw [abs_of_nonneg h0]; linarith, h0, by linarith⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, h6, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    rcases GenUpToWf.f_mem_Ico_cases ht with hO | ⟨hN0, hN1⟩
    · exact h1 t hO
    · exact n1 t hN0 hN1
  · intro l hl hpb t ht
    have hlj := hguard l hpb
    rcases GenUpToWf.f_mem_Ico_cases ht with hO | ⟨hN0, hN1⟩
    · by_cases hne : l = j + 1
      · exact (not_old_of_new (congrArg S.tIn hne) hO).elim
      · exact h2 l hl (hold l hlj hne) t hO
    · exact n2 l hl hlj t hN0 hN1
  · intro i l hi hl hpi hpl t hti htl
    have hij := hguard i hpi
    have hlj := hguard l hpl
    rcases GenUpToWf.f_mem_Ico_cases hti with hOi | ⟨hN0, hN1⟩
    · rcases GenUpToWf.f_mem_Ico_cases htl with hOl | ⟨hN0', hN1'⟩
      · by_cases hnei : i = j + 1
        · exact (not_old_of_new (congrArg S.tIn hnei) hOi).elim
        by_cases hnel : l = j + 1
        · exact (not_old_of_new (congrArg S.tIn hnel) hOl).elim
        exact h3 i l hi hl (hold i hij hnei) (hold l hlj hnel) t hOi hOl
      · exact n3 i l hi hij hl hlj t hN0' hN1'
    · exact n3 i l hi hij hl hlj t hN0 hN1
  · intro l hl hpb t ht
    have hlj := hguard l hpb
    rcases GenUpToWf.f_mem_Ico_cases ht with hO | ⟨hN0, hN1⟩
    · by_cases hne : l = j + 1
      · exact (not_old_of_new (congrArg S.tIn hne) hO).elim
      · exact h4 l hl (hold l hlj hne) t hO
    · exact n4 l hl hlj t hN0 hN1
  · intro t ht
    rcases GenUpToWf.f_mem_Ico_cases ht with hO | ⟨hN0, hN1⟩
    · exact h5 t hO
    · exact (hpsi_new t hN0 hN1).1
  · intro t ht
    rcases GenUpToWf.f_mem_Ico_cases ht with hO | ⟨hN0, hN1⟩
    · exact h7 t hO
    · exact (hpsi_new t hN0 hN1).2
  · intro t ht
    rcases GenUpToWf.f_mem_Ico_cases ht with hO | ⟨hN0, hN1⟩
    · exact h8 t hO
    · exact n5 t hN0 hN1
  · intro hpb
    by_cases hj1 : j = 1
    · exact n9 hj1
    · have hj2 : 2 ≤ j := by grind
      exact h9 (plantedBefore_of_le hchain hj2)
  · intro t ht
    rcases GenUpToWf.f_mem_Ico_cases ht with hO | ⟨hN0, hN1⟩
    · exact h10 t hO
    · exact n10 t hN0 hN1
  · intro q hq hpb t ht
    have hqj := hguard q hpb
    rcases GenUpToWf.f_mem_Ico_cases ht with hO | ⟨hN0, hN1⟩
    · by_cases hne : q = j + 1
      · exact (not_old_of_new (congrArg S.tIn hne) hO).elim
      · exact h11 q hq (hold q hqj hne) t hO
    · exact n11 q hq hqj t hN0 hN1

section FromSteps

open SkeletonReadout

/-- For valid windows, an admissible compatible design and `ε ≤ 1/4`, `(1 + ε) s* ≤ psiPlus`. -/
private theorem psiPlus_ge {W : StageWindows} {P : DesignParams} {ε : ℝ} (hW : W.Valid)
    (hP : P.Admissible)
    (hPW : P.Compatible W) (hε : ε ≤ 1 / 4) : (1 + ε) * P.sStar ≤ P.psiPlus := by
  obtain ⟨hcL, hH2, hΛ, -, hs0, hs8, -⟩ := Stage1Standing.design_facts hW hP hPW
  unfold DesignParams.psiPlus DesignParams.zPlus
  have hsin : P.sStar / 2 ≤ Real.sin P.sStar := by
    have h := Real.sin_gt_sub_cube hs0
    have hc : P.sStar ^ 3 ≤ P.sStar := by cas
    nlinarith
  have h1 : (9 / 2) * (P.sStar / 2) ≤ P.cLam * P.Lambda1 * P.H2 * Real.sin P.sStar := by
    have h12 : (3 / 2) * 3 ≤ P.cLam * P.Lambda1 := mul_le_mul hcL.le hΛ (by norm_num) (by linarith)
    have h123 : (3 / 2) * 3 * 1 ≤ P.cLam * P.Lambda1 * P.H2 :=
      mul_le_mul h12 hH2 zero_le_one (by nlinarith)
    exact mul_le_mul (by linarith) hsin (by linarith) (by nlinarith)
  nlinarith

/-- Extends `AngleBoundsUpTo` across stage `j + 1 ≥ 2` from `HypH`, the time facts and the hold
steps `HoldOlderLayers`, `HoldAngles` and `HoldLengths`. -/
private theorem e_upTo_of_steps {W : StageWindows} {L : StageLetters} {P : DesignParams}
    {ε εs N1 : ℝ} {k : ℕ → ℕ} {C : HypConsts} {S : SkeletonReadout} (j : ℕ) (hj : 1 ≤ j)
    (H : HypH C P N1 k S (j + 1))
    (hnew : S.tIn (j + 1) < S.tA (j + 1) ∧ S.tA (j + 1) < S.tOne (j + 1) ∧
      S.tOne (j + 1) < S.tB (j + 1) ∧ S.tB (j + 1) = S.tIn (j + 1 + 1))
    (hW : W.Valid) (hP : P.Admissible) (hPW : P.Compatible W) (hLv : L.Valid)
    (hsm : SmallEnough W L P ε εs) (hε : 0 < ε) (hεle : ε ≤ 1 / 4) (hεs : 0 < εs)
    (hspos : ∀ l : ℕ, 2 ≤ l → l ≤ j + 1 → 0 < S.sTilt P N1 k l)
    (hssmall : ∀ l : ℕ, 2 ≤ l → l ≤ j + 1 → 2 * W.Cvth * S.sTilt P N1 k l ≤ εs * P.sStar)
    (hii : HoldOlderLayers W L P ε εs N1 k S (j + 1)) (hv : HoldAngles L P ε εs N1 k S (j + 1))
    (hvi : HoldLengths W L P ε εs N1 k S (j + 1))
    (he : AngleBoundsUpTo W P ε N1 k S (S.tIn (j + 1))) :
    AngleBoundsUpTo W P ε N1 k S (S.tB (j + 1)) := by
  obtain ⟨hA, hB, hCψ, hD, hpsidot⟩ := hv
  obtain ⟨-, hF, hG⟩ := hvi
  obtain ⟨-, -, hI, hvthTop, hJ⟩ := hii
  have hs0 := hP.sStar_pos
  have hs8 := hPW.sStar_le
  have hkVF : L.kVarthetaFloor * εs ≤ ε :=
    le_trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hεs.le) hsm.vartheta_eps
  have hkVH : L.kVarthetaHi * εs ≤ ε :=
    le_trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hεs.le)
      hsm.vartheta_eps
  have hkVH0 : 0 ≤ L.kVarthetaHi * εs := (mul_pos hLv.kVarthetaHi_pos hεs).le
  have hkT : L.kTheta0 * εs ≤ ε := hsm.theta0_eps
  have hkPsi : L.kPsi * εs ≤ ε := hsm.psi_eps
  have hkG : L.kCalGsharp * εs ≤ ε := hsm.calG_eps
  obtain ⟨hzLo, hzHi⟩ := hsm.zetaLen_window
  have hεs_le : εs ≤ ε := hsm.epss_le_eps
  obtain ⟨hcv', hCv⟩ := hsm.vartheta_window
  have hcv : W.cvth ≤ 2 / 3 - L.kVarthetaFloor * εs :=
    hcv'.trans (by nlinarith [le_max_left L.kVarthetaFloor L.kVarthetaLand, hεs.le])
  have hw : ∀ t, S.tIn (j + 1) ≤ t → t < S.tB (j + 1) → t ∈ S.Wwin (j + 1) :=
    fun t h0 h1 ↦ ⟨h0, h1.le⟩
  have hs_small : ∀ l : ℕ, 2 ≤ l → l ≤ j + 1 → S.sTilt P N1 k l ≤ εs / 16 := by
    intro l hl2 hl
    have h := hssmall l hl2 hl
    have hsl := hspos l hl2 hl
    nlinarith
  refine e_upTo_extend j ((UpToGlue.plantedBefore_tIn_iff_of_hypH H).2 (Nat.lt_succ_self j)) ?_ ?_
    hs0 (psiPlus_ge hW hP hPW hεle) he ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by linarith)
  · linarith [hnew.1, hnew.2.1, hnew.2.2.1]
  · exact hnew.2.2.2.le
  · intro t h0 h1
    have h := hJ t (hw t h0 h1)
    unfold SkeletonReadout.vartheta at h
    exact h
  · intro l hl2 hl t h0 h1
    have hwt := hw t h0 h1
    have hs := hspos l hl2 hl
    have hlo := (hA (l - 1) l (by omega) (by omega) hl t hwt).1
    rw [show l - 1 + 1 = l by omega] at hlo
    have hϑ : S.thetaPair (l - 1) l t = S.vartheta l t := rfl
    rw [hϑ] at hlo
    have hhi : S.vartheta l t ≤ (1 + L.kVarthetaHi * εs) * S.sTilt P N1 k l := by
      by_cases hlj : l ≤ j
      · exact (hI l hl2 (by omega)).1 t hwt
      · have : l = j + 1 := by omega
        subst this
        exact hvthTop t hwt
    have hcv0 := hW.cvth_pos
    have hfloor : W.cvth * S.sTilt P N1 k l ≤ S.vartheta l t :=
      le_trans (mul_le_mul_of_nonneg_right hcv hs.le) hlo
    have hceil : S.vartheta l t ≤ (1 + ε) * S.sTilt P N1 k l :=
      hhi.trans (mul_le_mul_of_nonneg_right (by linarith) hs.le)
    refine ⟨hfloor, hhi.trans (mul_le_mul_of_nonneg_right hCv hs.le),
      le_trans (mul_le_mul_of_nonneg_right (by linarith) hs.le) hlo, hceil,
      lt_of_lt_of_le (mul_pos hcv0 hs) hfloor, ?_⟩
    have := hs_small l hl2 hl
    have hπ := Real.pi_gt_three
    nlinarith
  · intro i l hi hij hl hlj t h0 h1
    have hwt := hw t h0 h1
    have htilt : ∀ n : ℕ, 1 ≤ n → S.tilt n t = S.phi n t := fun n hn ↦ ite_eq_right (by omega)
    rcases lt_trichotomy i l with hlt | heq | hgt
    · obtain ⟨hlo, hhi⟩ := hA i l hi hlt hlj t hwt
      unfold SkeletonReadout.thetaPair at hlo hhi
      rw [htilt i hi, htilt l hl] at hlo hhi
      have hs := hspos (i + 1) (by omega) (by omega)
      have hsm' := hs_small (i + 1) (by omega) (by omega)
      have h0' : 0 ≤ S.phi l t - S.phi i t :=
        le_trans (mul_nonneg (by linarith) hs.le) hlo
      rw [abs_sub_comm, abs_of_nonneg h0']
      have h2 : (1 + L.kVarthetaHi * εs) * (1 + ε) * S.sTilt P N1 k (i + 1) ≤
          (5 / 4 * (5 / 4)) * (εs / 16) :=
        mul_le_mul (mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)) hsm' hs.le
          (by norm_num)
      linarith
    · subst heq; rw [sub_self, abs_zero]; exact hε.le
    · obtain ⟨hlo, hhi⟩ := hA l i hl hgt hij t hwt
      unfold SkeletonReadout.thetaPair at hlo hhi
      rw [htilt i hi, htilt l hl] at hlo hhi
      have hs := hspos (l + 1) (by omega) (by omega)
      have hsm' := hs_small (l + 1) (by omega) (by omega)
      have h0' : 0 ≤ S.phi i t - S.phi l t :=
        le_trans (mul_nonneg (by linarith) hs.le) hlo
      rw [abs_of_nonneg h0']
      have h2 : (1 + L.kVarthetaHi * εs) * (1 + ε) * S.sTilt P N1 k (l + 1) ≤
          (5 / 4 * (5 / 4)) * (εs / 16) :=
        mul_le_mul (mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)) hsm' hs.le
          (by norm_num)
      linarith
  · intro l hl1 hl t h0 h1
    obtain ⟨hlo, hhi⟩ := hB l hl1 hl t (hw t h0 h1)
    exact ⟨hlo, hhi.trans (mul_le_mul_of_nonneg_right (by linarith) hs0.le)⟩
  · intro t h0 h1
    obtain ⟨hlo, hhi⟩ := hCψ t (hw t h0 h1)
    exact ⟨le_trans (mul_le_mul_of_nonneg_right (by linarith) hs0.le) hlo,
      hhi.trans (mul_le_mul_of_nonneg_right (by linarith) hs0.le)⟩
  · intro hj1
    subst hj1
    have htB : S.tB 1 = S.tIn 2 := (H.times 1 le_rfl (by norm_num)).2.2.2
    rw [htB]
    exact hD rfl
  · intro t h0 h1
    exact hpsidot t ⟨h0, h1⟩
  · intro q hq hqm t h0 h1
    obtain ⟨⟨hzlo, hzhi⟩, -⟩ := hF q hq hqm t (hw t h0 h1)
    obtain ⟨hgpos, hgle', -⟩ := hG q hq hqm t (hw t h0 h1)
    have hk0 : 0 < 1 + L.kCalGsharp * εs := by
      have := hLv.kCalGsharp_pos
      positivity
    have hX : 0 < S.sigma (q - 1) * S.Gam P N1 k q :=
      (mul_pos_iff_of_pos_left hk0).1 (hgpos.trans_le hgle')
    refine ⟨hgpos, hgle'.trans (mul_le_mul_of_nonneg_right (by linarith) hX.le), ?_, ?_⟩
    · intro hq1
      subst hq1
      have h01 : S.thetaPair 0 1 t = P.sStar := by
        have h := hJ t (hw t h0 h1)
        unfold SkeletonReadout.vartheta at h
        exact h
      unfold SkeletonReadout.calG
      rw [Finset.sum_range_one, show S.ramp P N1 k 0 t = 1 from ite_eq_left rfl,
        show S.Aamp P N1 0 t = P.A0 from ite_eq_left rfl, h01]
      unfold SkeletonReadout.Gam stageRate stageTilt
      rw [ite_eq_left le_rfl, show (1 - 1 : ℕ) = 0 from rfl, H.sigma_zero]
      unfold DesignParams.sigma0
      rw [one_mul, ← mul_assoc, Real.mul_self_sqrt (zero_le_one.trans hP.one_le_A0)]
    · unfold SkeletonReadout.rho
      have hz0 : 0 < W.zetaLo := hW.zetaLo_pos
      have hlo : W.zetaLo ≤ ‖S.zeta q t‖ := hzLo.trans hzlo
      have hhi : ‖S.zeta q t‖ ≤ W.zetaHi := hzhi.trans hzHi
      have hpos : 0 < ‖S.zeta q t‖ := hz0.trans_le hlo
      have h1' := Real.log_le_log hz0 hlo
      have h2' := Real.log_le_log hpos hhi
      rw [abs_le]
      constructor
      · have : -W.rhoMinus = Real.log W.zetaLo := by unfold StageWindows.rhoMinus; ring
        linarith [le_max_left W.rhoMinus W.rhoPlus]
      · exact h2'.trans (le_max_right _ _)

end FromSteps

section Record

open Leaves Protocol Protocol.StageSetup

/-- For leaf data in standing with the stage conclusions, the times of the new readout stage are
ordered and it ends when the next begins. -/
private theorem times_newStage {d : LeafData} (hst : GenStanding d)
    (hC : StageConclusions d.pd.pr d.pd.th (Readout.stageSetup d.pd d.j)
      ((recordOf d).runData d.pd d.j)) :
    d.S.tIn (d.j + 1) < d.S.tA (d.j + 1) ∧ d.S.tA (d.j + 1) < d.S.tOne (d.j + 1) ∧
      d.S.tOne (d.j + 1) < d.S.tB (d.j + 1) ∧ d.S.tB (d.j + 1) = d.S.tIn (d.j + 1 + 1) := by
  have hG : 0 < (Readout.stageSetup d.pd d.j).inp.Gam := by
    have h := hst.sched.Gam_pos
    unfold LeafData.S at h
    rw [ReadoutDict.readout_Gam_succ] at h
    exact h
  have hL : 0 < (Readout.stageSetup d.pd d.j).inp.Lam := by
    have h := hst.sched.Lam_pos
    rw [ReadoutDict.readout_Lam_succ] at h
    exact h
  have hb : 0 < (Readout.stageSetup d.pd d.j).inp.blendLen /
      (Readout.stageSetup d.pd d.j).inp.Gam := by
    have e : (Readout.stageSetup d.pd d.j).inp.blendLen = 1 :=
      ReadoutDict.inputs_blendLen d.W d.P d.N1 d.k d.j
    rw [e]; exact div_pos one_pos hG
  have hs : 0 < (Readout.stageSetup d.pd d.j).inp.steerLen /
      (Readout.stageSetup d.pd d.j).inp.Gam := by
    have e : (Readout.stageSetup d.pd d.j).inp.steerLen =
        1 + 1 / (Readout.stageSetup d.pd d.j).inp.Lam :=
      ReadoutDict.inputs_steerLen d.W d.P d.N1 d.k d.j
    rw [e]
    have : 0 < 1 / (Readout.stageSetup d.pd d.j).inp.Lam := div_pos one_pos hL
    exact div_pos (by linarith) hG
  exact CloseTimes.times_new_of_conclusions d.W d.P d.N1 d.k (m := d.j + 1) (by omega) hC hb hs

/-- For leaf data in standing with the stage conclusions and the hold steps, `AngleBoundsUpTo`
extends from `tIn (j + 1)` to `tB (j + 1)`. -/
private theorem e_continue {d : LeafData} (hst : GenStanding d)
    (hC : StageConclusions d.pd.pr d.pd.th (Readout.stageSetup d.pd d.j)
      ((recordOf d).runData d.pd d.j))
    (hspos : ∀ l : ℕ, 2 ≤ l → l ≤ d.j + 1 → 0 < d.S.sTilt d.P d.N1 d.k l)
    (hssmall : ∀ l : ℕ, 2 ≤ l → l ≤ d.j + 1 →
      2 * d.W.Cvth * d.S.sTilt d.P d.N1 d.k l ≤ d.epsS * d.P.sStar)
    (hii : HoldOlderLayers d.W d.L d.P d.eps d.epsS d.N1 d.k d.S (d.j + 1))
    (hv : HoldAngles d.L d.P d.eps d.epsS d.N1 d.k d.S (d.j + 1))
    (hvi : HoldLengths d.W d.L d.P d.eps d.epsS d.N1 d.k d.S (d.j + 1))
    (he : AngleBoundsUpTo d.W d.P d.eps d.N1 d.k d.S (d.S.tIn (d.j + 1))) :
    AngleBoundsUpTo d.W d.P d.eps d.N1 d.k d.S (d.S.tB (d.j + 1)) :=
  e_upTo_of_steps d.j hst.one_le hst.hH (times_newStage hst hC) hst.hW hst.hP hst.hPW
    hst.hL hst.hsmall
    hst.hε (le_trans hst.hεle ((min_le_left _ _).trans (min_le_left _ _))) hst.hεs hspos hssmall
    hii hv hvi he

end Record

section Head

open Leaves Protocol Protocol.StageSetup

/-- For leaf data in standing the tilts of stages `2 ≤ l ≤ j + 1` are positive and
`2 Cvth s_l ≤ εs s*`. -/
private theorem tilt_facts {d : LeafData} (hst : GenStanding d) :
    (∀ l : ℕ, 2 ≤ l → l ≤ d.j + 1 → 0 < d.S.sTilt d.P d.N1 d.k l) ∧
      (∀ l : ℕ, 2 ≤ l → l ≤ d.j + 1 →
        2 * d.W.Cvth * d.S.sTilt d.P d.N1 d.k l ≤ d.epsS * d.P.sStar) := by
  have s3 := ScheduleFacts.S3 hst.hschedF (m := d.j + 1) hst.clockLaw
  exact ⟨fun l hl2 hl ↦ SchedS3.s_pos s3 hl2 hl, fun l hl2 hl ↦ SchedS3.cone_s s3 hl2 hl⟩

/-- The hold steps `HoldOlderLayers`, `HoldAngles` and `HoldLengths` at stage `j + 1`, the inputs of
part (e). -/
structure EInputs (d : LeafData) : Prop where
  /-- The hold-phase amplitude estimates hold for the older layers. -/
  holdOlderLayers : HoldOlderLayers d.W d.L d.P d.eps d.epsS d.N1 d.k d.S (d.j + 1)
  /-- The hold-phase angle estimates hold for the layer family. -/
  holdAngles : HoldAngles d.L d.P d.eps d.epsS d.N1 d.k d.S (d.j + 1)
  /-- The hold-phase covector-length estimates hold for the layer family. -/
  holdLengths : HoldLengths d.W d.L d.P d.eps d.epsS d.N1 d.k d.S (d.j + 1)

/-- If every leaf data in standing with the closed statements, the stage conclusions, the time and
schedule facts and the stage index has its `EInputs`, then the export leaf `GenExportAngleBounds`
holds. -/
private theorem head_e_of_inputs
    (h : ∀ d : LeafData, GenStanding d → CloseStatements →
      StageConclusions d.pd.pr d.pd.th (Readout.stageSetup d.pd d.j)
        ((recordOf d).runData d.pd d.j) →
      CloseStep.TimesFacts d.C d.P d.N1 d.k d.S (d.j + 1) → SchedFacts d.P d.N1 d.k d.S (d.j + 1) →
      Readout.stageIndex d.pd (Readout.tIn d.pd (d.j + 1)) = d.j + 1 → EInputs d) :
    GenExportAngleBounds recordOf := by
  intro d hst hCS hC hT hSn hIdx hprev
  obtain ⟨hii, hv, hvi⟩ := h d hst hCS hC hT hSn hIdx
  obtain ⟨hpos, hcone⟩ := tilt_facts hst
  exact e_continue hst hC hpos hcone hii hv hvi hprev.e

end Head

section Rec

open Leaves Protocol Protocol.StageSetup

/-- The export leaf `GenExportAngleBounds` for the box record `recordOf`. -/
theorem e_rec : GenExportAngleBounds recordOf :=
  head_e_of_inputs fun d hst hCS hC _ _ hIdx ↦
    have U := CloseInstancesB.upperAt_top d hst hC hIdx hCS
    ⟨U.holdOlderLayers, U.holdAngles, U.holdLengths⟩

end Rec

end GenUpToE
end StageAux
end Skeleton
end AffineCore
