/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Cascade.Statement.Main
import AffineCore.Cascade.Construction.Lem58BoundAux
import AffineCore.Cascade.Construction.CascIOwnedGlueAux
import AffineCore.Cascade.Framework.Classes
import CAS.Continuum.Interval.Inclusion.Elementary
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# The boundedness part up to the stage order

`casc_i_bdd_upto_of` proves `cascadeLemma_i_bdd_upto_closed`, finiteness of the space-time `C^k`
norms of the layer temperature and stream function for `k ≤ k_m`, from the uniform bounds of
Proposition 5.7 (i), Lemma 5.8 (b) and the existence of hatted frames. The order budget
`kk + 2j + 1 ≤ rStar k m` for `kk ≤ k_m` and `j ≤ J` makes the uniform bounds available.
-/

public section

noncomputable section
open Real Set
open scoped ContDiff Topology ENNReal

namespace AffineCore.Construction.Cascade.CascIBddUptoAux

open AffineCore AffineCore.Cascade AffineCore.Construction.Cascade.SpaceTimeNormFacts

/-- `kk + 2j + 1 ≤ rStar k m` for `kk ≤ k_m` and `j ≤ J k m`. -/
private theorem casc_i_bdd_budget (k : ℕ → ℕ) (m : ℕ) {kk j : ℕ} (hkk : kk ≤ k m) (hj : j ≤ J k m) :
    kk + 2 * j + 1 ≤ rStar k m := by
  unfold J at hj; unfold rStar; omega

/-- A finite sum of functions in `YMem` with the frame weight lies in `YMem` with weight 1 and some
amplitude. -/
private theorem casc_i_bdd_sum_sharp {D : CascadeClasses.Frame} {n J : ℕ}
    {f : ℕ → CascadeClasses.P3 → ℝ}
    {A : ℕ → ℝ} (h : ∀ j, j ≤ J → CascadeClasses.YMem D D.wt (A j) n (f j)) :
    ∃ B : ℝ, 0 ≤ B ∧ CascadeClasses.YMem D (fun _ ↦ 1) B n
      (fun z ↦ ∑ j ∈ Finset.range (J + 1), f j z) := by
  have hwt : ∀ t ∈ D.I, 0 ≤ D.wt t := fun _ ht ↦ D.wt_nonneg ht
  have hA : ∀ j ∈ Finset.range (J + 1), 0 ≤ A j := fun j hj ↦
    (h j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))).amp_nonneg D.weight_wt
  have hs := AffineCore.CascadeClasses.YMem.sum (Finset.range (J + 1)) A f hwt hA
    (fun j hj ↦ (h j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))))
  exact ⟨_, Finset.sum_nonneg hA, hs.toSharp⟩

/-- The cascade lemma hypotheses include the base cascade hypotheses. -/
private theorem casc_i_bdd_base {W : LemmaSWindows} {Lc : CascadeLetters} {P : DesignParams}
    {B : ProfileBounds} {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ}
    {Cb Cprime cj CRc : ℕ → ℝ} {K : ℝ} {Θb Ψb : ℝ → BoussinesqBlowup.R2 → ℝ} {LC : LevelTableCoeffs}
    {rfrak : ℕ → ℝ} {L : LayerCoeffs} {Minv : ℝ → Mat2} {ah bh : ℝ → ℝ}
    {Sc : CascadeClasses.Scales} {Y : ℕ → LevelPair}
    (hhyp :
      CascadeLemmaHyp W Lc P B ε N1 k S m Cb Cprime cj CRc K Θb Ψb LC rfrak L Minv ah bh Sc Y) :
    CascadeHypBase W Lc P B ε N1 k S m Cb Cprime cj CRc K (masterK Lc.cK CRc (Cbar Cb) rfrak LC) :=
  hhyp.1.1

/-- The cascade lemma hypotheses give the base cascade hypotheses with the master thresholds, the
layer scales, the pins, `Ystar ≤ thetaStar`, the level setting, the planting time of the scales and
the agreement of `ζ` and `Minv` with the hatted `Mi` on the window. -/
theorem casc_i_bdd_data {W : LemmaSWindows} {Lc : CascadeLetters} {P : DesignParams}
    {B : ProfileBounds} {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ}
    {Cb Cprime cj CRc : ℕ → ℝ} {K : ℝ} {Θb Ψb : ℝ → BoussinesqBlowup.R2 → ℝ} {LC : LevelTableCoeffs}
    {rfrak : ℕ → ℝ} {L : LayerCoeffs} {Minv : ℝ → Mat2} {ah bh : ℝ → ℝ}
    {Sc : CascadeClasses.Scales} {Y : ℕ → LevelPair}
    (hhyp :
      CascadeLemmaHyp W Lc P B ε N1 k S m Cb Cprime cj CRc K Θb Ψb LC rfrak L Minv ah bh Sc Y)
    {M Mi : ℝ → Mat2} (hHat : HattedFrameAt P N1 k S m M Mi) :
    CascadeHypBase W Lc P B ε N1 k S m Cb Cprime cj CRc K (masterK Lc.cK CRc (Cbar Cb) rfrak LC)
      ∧ IsLayerScales P N1 S m Sc ∧ LayerPins P N1 k S m L Minv ah bh
      ∧ Sc.Ystar ≤ thetaStar P N1 W.CTheta m
      ∧ LevelSetting Sc.toFrame L (S.M m) Minv (S.zeta m) (S.Gbelow P N1 k m) (S.ramp P N1 k m)
          (S.Theta m) (S.OmegaHat P N1 m) (fun t ↦ S.ramp P N1 k m t * S.Theta m t)
          (fun t ↦ S.ramp P N1 k m t * S.OmegaHat P N1 m t) P.F P.fBump ah bh (J k m) Y
      ∧ Sc.tin = S.tIn m
      ∧ ∀ t ∈ S.Iwin m, S.zeta m t = TwoScale.covec (Mi t) (S.p m) ∧ S.Minv m t = Mi t := by
  obtain ⟨hcas, -, hSc, hpins, hYs, hset⟩ := hhyp
  refine ⟨hcas.1, hSc, hpins, hYs, hset, hSc.1.2.1, fun t ht ↦ ?_⟩
  obtain ⟨-, -, hz, -⟩ := hcas.1.2.2.2 t ht
  have hMi := (hHat.2.2.2.2.2 t ht).2
  exact ⟨by rw [hz, hMi], hMi.symm⟩

/-- A bound on the norm of the lift through flow maps that agree with the readout on the window
bounds the norm of the readout's lift, and is finite. -/
theorem casc_i_bdd_finite {P : DesignParams} {N1 : ℝ} {S : SkeletonReadout} {m : ℕ}
    {Sc : CascadeClasses.Scales} (htin : Sc.tin = S.tIn m) {Mi : ℝ → Mat2}
    (hagree : ∀ t ∈ S.Iwin m, S.zeta m t = TwoScale.covec (Mi t) (S.p m) ∧ S.Minv m t = Mi t)
    {kk : ℕ} {G : CascadeClasses.P3 → ℝ} {Bg : ℝ}
    (hG : CascadeClasses.YMem Sc.toFrame (fun _ ↦ 1) Bg kk G) {c : ℝ}
    (hb : Planar.cnormST (S.Iwin m) kk (fun t x ↦ CascadeClasses.natural (N P N1 m)
      (fun τ ↦ TwoScale.covec (Mi τ) (S.p m)) Mi G (t, x)) ≤ ENNReal.ofReal c) :
    Planar.cnormST (Ico 0 S.Tstar) kk
      (fun t x ↦ CascadeClasses.natural (N P N1 m) (S.zeta m) (S.Minv m) G (t, x)) < ⊤ := by
  have hvan : ∀ t, t < S.tIn m → ∀ x : BoussinesqBlowup.R2,
      ∀ (ζ : ℝ → BoussinesqBlowup.R2) (Mv : ℝ → Mat2),
      CascadeClasses.natural (N P N1 m) ζ Mv G (t, x) = 0 := by
    intro t ht x ζ Mv
    change G (t, _, _) = 0
    exact hG.vanish _ (by rw [htin]; exact ht.le)
  have heq : ∀ t ∈ Ico 0 S.Tstar,
      (fun x ↦ CascadeClasses.natural (N P N1 m) (S.zeta m) (S.Minv m) G (t, x))
        = fun x ↦ CascadeClasses.natural (N P N1 m) (fun τ ↦ TwoScale.covec (Mi τ) (S.p m)) Mi G
            (t, x) := by
    intro t ht
    funext x
    rcases lt_or_ge t (S.tIn m) with h1 | h1
    · rw [hvan t h1, hvan t h1]
    · obtain ⟨hz, hM⟩ := hagree t ⟨h1, ht.2⟩
      change G (t, _, _) = G (t, _, _)
      rw [hz, hM]
  rw [lem_5_8_bound_cnormST_congr heq]
  have hb' : Planar.cnormST (Ico (S.tIn m) S.Tstar) kk (fun t x ↦ CascadeClasses.natural (N P N1 m)
      (fun τ ↦ TwoScale.covec (Mi τ) (S.p m)) Mi G (t, x)) ≤ ENNReal.ofReal c := hb
  exact lt_of_le_of_lt (lem_5_8_bound_cnormST_Ico_le_of_vanish (tin := S.tIn m)
    (fun t ht ↦ funext (fun x ↦ hvan t ht x _ _)) kk hb') ENNReal.ofReal_lt_top

/-- The boundedness part of the cascade lemma up to the stage order, from Proposition 5.7 (i), Lemma
5.8 (b) and hatted frames. -/
theorem casc_i_bdd_upto_of (h57 : LevelBoundsStatement) (h58b : LiftBoundStatement)
    (hHF : HattedFrameAtExistsClosed) : cascadeLemma_i_bdd_upto_closed := by
  intro W Lc A Cb P B ε Cprime cj CRc
  obtain ⟨LC, hLC, Nstar, H⟩ := h57 W Lc A Cb P B ε Cprime cj CRc
  refine ⟨LC, hLC, fun _ ↦ 0, fun _ ↦ le_rfl, Nstar, ?_⟩
  intro N1 k S hStd hLcV _ hN1 m hm K Θb Ψb L Minv ah bh Sc Y hhyp
  obtain ⟨M, Mi, -, -, hHat, -⟩ :=
    hHF W Lc P B ε N1 k S m Cb Cprime cj CRc K _ (casc_i_bdd_base hhyp)
  obtain ⟨hbase, hSc, hpins, hYs, hset, htin, hagree⟩ := casc_i_bdd_data hhyp hHat
  have h57m := H N1 k S hStd hLcV hN1 m hm K _ L Minv ah bh Sc Y hbase hSc hpins hYs hset
  obtain ⟨hlev, -, -, -⟩ := h57m
  have h58 := h58b.2 W Lc P B ε N1 k S m Cb Cprime cj CRc K _ M Mi Sc hbase hSc hHat
  intro kk hkk
  have hθ : ∀ j, j ≤ J k m → CascadeClasses.YMem Sc.toFrame Sc.toFrame.wt
      (LC.calC j kk * Sc.Ystar * levelGain P N1 m ^ j) kk (lvV Y j) := by
    intro j hj
    have := (hlev j kk hj (casc_i_bdd_budget k m hkk hj)).1
    rwa [show lvV (truncLv Y (J k m + 1)) j = lvV Y j by
      simp [lvV, CascIOwnedGlueAux.casc_i_own_g_truncLv_of_lt Y (Nat.lt_succ_of_le hj)]] at this
  have hψ : ∀ j, j ≤ J k m → CascadeClasses.YMem Sc.toFrame Sc.toFrame.wt
      (pfrak W Cb kk * LC.calC j kk * (Sc.Ystar / (L.N * L.sigma)) * levelGain P N1 m ^ j) kk
      (PsiLv L Y j) := by
    intro j hj
    have := (hlev j kk hj (casc_i_bdd_budget k m hkk hj)).2.2.toYMem
    rwa [show PsiLv L (truncLv Y (J k m + 1)) j = PsiLv L Y j by
      simp [PsiLv, lvW, CascIOwnedGlueAux.casc_i_own_g_truncLv_of_lt Y
          (Nat.lt_succ_of_le hj)]] at this
  obtain ⟨Bθ, hBθ, hsumθ⟩ := casc_i_bdd_sum_sharp hθ
  obtain ⟨Bψ, hBψ, hsumψ⟩ := casc_i_bdd_sum_sharp hψ
  have hkkr : kk ≤ rStar k m := by unfold rStar; omega
  have bθ := (h58 kk Bθ _ hkkr hBθ hsumθ).1
  have bψ := (h58 kk Bψ _ hkkr hBψ hsumψ).1
  refine ⟨?_, ?_⟩
  · change Planar.cnormST (Ico 0 S.Tstar) kk (fun t x ↦ CascadeClasses.natural (N P N1 m) (S.zeta m)
      (S.Minv m) (Fields.sumUpTo (J k m) (lvV Y)) (t, x)) < ⊤
    exact casc_i_bdd_finite htin hagree hsumθ bθ
  · change Planar.cnormST (Ico 0 S.Tstar) kk (fun t x ↦ CascadeClasses.natural (N P N1 m) (S.zeta m)
      (S.Minv m) (Fields.sumUpTo (J k m) (PsiLv L Y)) (t, x)) < ⊤
    exact casc_i_bdd_finite htin hagree hsumψ bψ

end AffineCore.Construction.Cascade.CascIBddUptoAux
