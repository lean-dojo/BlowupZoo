/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Cascade.Statement.Main
import AffineCore.Cascade.Construction.AllOrdersXDataAux
import AffineCore.Cascade.Construction.HypFacets
import AffineCore.Cascade.Framework.Operators
import CAS.Continuum.Interval.Inclusion.Elementary
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# Finite norms of lifts for the boundedness part

We supply the second input of `CascIBddAux.casc_i_bdd_of`: under the cascade lemma hypotheses there
is a hatted frame of the layer through which every class member lifts to a function of finite
space-time `C^k` norm on the window (`casc_i_bdd_c_main`), by Lemma 5.8 (b) at the stage.
-/

public section

noncomputable section
open Real Set
open scoped ContDiff Topology ENNReal

namespace AffineCore.Construction.Cascade.CascIBddCompAux

open AffineCore AffineCore.Cascade
open AffineCore.Construction.Cascade.NaturalLiftBound
open AffineCore.Construction.Cascade.AllOrdersXDataAux

/-- The cascade lemma hypotheses include the scales of layer `m`. -/
private theorem casc_i_bdd_c_scales {W : LemmaSWindows} {Lc : CascadeLetters} {P : DesignParams}
    {B : ProfileBounds} {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ}
    {Cb Cprime cj CRc : ℕ → ℝ} {K : ℝ} {Θb Ψb : ℝ → BoussinesqBlowup.R2 → ℝ} {LC : LevelTableCoeffs}
    {rfrak : ℕ → ℝ} {L : LayerCoeffs} {Minv : ℝ → Mat2} {ah bh : ℝ → ℝ}
    {Sc : CascadeClasses.Scales} {Y : ℕ → LevelPair}
    (h : CascadeLemmaHyp W Lc P B ε N1 k S m Cb Cprime cj CRc K Θb Ψb LC rfrak L Minv ah bh Sc Y) :
    IsLayerScales P N1 S m Sc := by
  obtain ⟨-, -, hSc, -⟩ := h
  exact hSc

/-- Given hatted frames, under the cascade lemma hypotheses there are hatted flow maps `M`, `Mi`
such that the lift through them of every `G` in `YMem` with weight 1 has finite space-time `C^kk`
norm on the window. -/
theorem casc_i_bdd_c_main (hHF : HattedFrameAtExistsClosed) :
    ∀ (W : LemmaSWindows) (Lc : CascadeLetters) (P : DesignParams) (B : ProfileBounds)
      (ε N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ) (Cb Cprime cj CRc : ℕ → ℝ) (K : ℝ)
      (Θb Ψb : ℝ → BoussinesqBlowup.R2 → ℝ) (LC : LevelTableCoeffs) (rfrak : ℕ → ℝ)
      (L : LayerCoeffs)
      (Minv : ℝ → Mat2) (ah bh : ℝ → ℝ) (Sc : CascadeClasses.Scales) (Y : ℕ → LevelPair),
      CascadeLemmaHyp W Lc P B ε N1 k S m Cb Cprime cj CRc K Θb Ψb LC rfrak L Minv ah bh Sc Y →
        ∃ M Mi : ℝ → Mat2, HattedFrameAt P N1 k S m M Mi ∧
          ∀ (kk : ℕ) (Bg : ℝ) (G : CascadeClasses.P3 → ℝ), 0 ≤ Bg →
            CascadeClasses.YMem Sc.toFrame (fun _ ↦ 1) Bg kk G →
              ∃ c : ℝ, Planar.cnormST (S.Iwin m) kk (fun t x ↦ CascadeClasses.natural (N P N1 m)
                (fun τ ↦ TwoScale.covec (Mi τ) (S.p m)) Mi G (t, x)) ≤ ENNReal.ofReal c := by
  intro W Lc P B ε N1 k S m Cb Cprime cj CRc K Θb Ψb LC rfrak L Minv ah bh Sc Y hhyp
  have hFr := (casc_i_bdd_c_scales hhyp).1
  obtain ⟨hcas, -⟩ := hhyp
  have hbase := hcas.base
  obtain ⟨M, Mi, hMs, hMis, hHat, hpin⟩ := hHF W Lc P B ε N1 k S m Cb Cprime cj CRc K _ hbase
  refine ⟨M, Mi, hHat, fun kk Bg G hBg hG ↦ ?_⟩
  have ht0 : Sc.toFrame.t0 = 0 := hFr.1
  have htin : Sc.toFrame.tin = S.tIn m := hFr.2.1
  have hT : Sc.toFrame.Tstar = S.Tstar := hFr.2.2.1
  have hcdom : Sc.toFrame.cdom = Ioo 0 S.Tstar := by
    change Ioo Sc.toFrame.t0 Sc.toFrame.Tstar = _; rw [ht0, hT]
  have hI : Sc.toFrame.I = S.Iwin m := by
    change Ico Sc.toFrame.tin Sc.toFrame.Tstar = Ico (S.tIn m) S.Tstar; rw [htin, hT]
  obtain ⟨X, hXN, hXp, hXz, hXM, hXE⟩ := xdata_allOrders P N1 k S m Sc.toFrame htin hT hcdom
    M Mi hMs hMis hbase.dbelow_smooth_open hpin hbase.smooth_frameM hbase.smooth_frameMinv
    hbase.smooth_dbelow (N P N1 m) (S.p m) kk
  obtain ⟨-, -, hinv2, -, hderMi, -⟩ := hHat
  have hinv : ∀ t ∈ Sc.toFrame.cdom, M t ∘L Mi t = 1 :=
    fun t ht ↦ (hinv2 t (hcdom ▸ ht)).2
  have hder : ∀ t ∈ Sc.toFrame.cdom, HasDerivAt Mi (-(Mi t ∘L S.Dbelow P N1 k m t)) t :=
    fun t ht ↦ hderMi t (hcdom ▸ ht)
  have hXz' : X.zeta = zetaF Mi X.p := by rw [hXp]; exact hXz
  refine ⟨(max 1 X.KXsh) ^ kk * Bg, ?_⟩
  rw [← hI, ← hXN, ← hXp]
  exact cnormST_le_of_forall_le (fun a w haw t ht x ↦
    (mixedPartial_liftF_le X hXz' hXM hXE (le_of_eq ht0.symm) hder hinv hG haw ht x).trans
      (pow_le_pow_of_le X.KXsh_nonneg hBg haw (fun _ ↦ le_rfl)))

end AffineCore.Construction.Cascade.CascIBddCompAux
