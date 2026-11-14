/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Cascade.Construction.HypFacets
import AffineCore.Cascade.Construction.LevelSettingFacets

public import AffineCore.Cascade.Statement.Main
import AffineCore.Cascade.Construction.CascadeIBddAux
import AffineCore.Cascade.Construction.CascIBddUptoAux
import AffineCore.Cascade.Construction.CascIBddCompAux
import AffineCore.Cascade.Construction.CascIBddMemAux
import AffineCore.Cascade.Construction.ForcesAllOrdersMemAux
import AffineCore.Cascade.Construction.ForcesCoeffsAllOrdersAux
import AffineCore.Cascade.Construction.CascadeIForcesAux
import AffineCore.Cascade.Construction.CascadeIForcesStageAux
import AffineCore.Cascade.Construction.CascadeIForcesRegAux
import AffineCore.Cascade.Construction.Lem58BoundAux
import AffineCore.Cascade.Proofs.CascadeLemmaIForcesBddUptoClosed

/-!
# Cascade lemma (i): finite norms of the forces in every order

The temperature force, the vorticity force and both components of the velocity force of a layer have
finite space-time `C^k` norms on `[0, T*)` for every `k` (`cascadeLemma_i_forces_bdd_closed.proof`).
The forces are written as the ramp rows plus the level rows of Lemma 5.5, and each row lies in a
class `YMem` with a finite amplitude.
-/

public section

noncomputable section
open Real Set
open scoped ContDiff Topology ENNReal

namespace AffineCore.Cascade

open BoussinesqBlowup TwoScale CascadeClasses
open AffineCore.Construction.Cascade
open AffineCore.Construction.Cascade.CascadeIForcesAux

namespace cascadeLemma_i_forces_bdd_closed.aux

/-- The temperature ramp row `∂_t V₀ + N c₁ ∂_s Ψ₀` lies in the class of order `k` with amplitude
`π_L A + |N| 2^k C B`, given class bounds `A` on the level zero temperature, `B` on its stream
function and `C` on the coefficient `c₁`. -/
private theorem cifb_rampTheta_mem (D : CascadeClasses.Frame) (L : LayerCoeffs) (Y : ℕ → LevelPair)
    {k : ℕ} {A B C : ℝ} (hC : 0 ≤ C)
    (hV : CascadeClasses.YMem D (fun _ ↦ 1) A (k + 1) (lvV Y 0))
    (hΨ : CascadeClasses.YMem D (fun _ ↦ 1) B (k + 1) (PsiLv L Y 0))
    (hc1 : CascadeClasses.TMem D (fun _ ↦ 1) C k L.c1) :
    CascadeClasses.YMem D (fun _ ↦ 1)
      (D.piL * A + |L.N| * (2 ^ k * C * B)) k (SthetaRamp L Y) := by
  have h1 := hV.dd_t
  have h2 := ((CascadeClasses.YMem.tlift_mul_sharp hc1 hC hΨ.dd_s).const_mul L.N)
  have hfun : SthetaRamp L Y = fun x ↦ CascadeClasses.dd CascadeClasses.Ltr.t.vec (lvV Y 0) x
      + L.N * (L.c1 x.1 * CascadeClasses.dd CascadeClasses.Ltr.s.vec (PsiLv L Y 0) x) := by
    funext x
    change CascadeClasses.dd CascadeClasses.Ltr.t.vec (lvV Y 0) x
        + L.N * L.c1 x.1 * CascadeClasses.dd CascadeClasses.Ltr.s.vec (PsiLv L Y 0) x = _
    rw [mul_assoc]
  rw [hfun]
  exact h1.add h2

/-- The vorticity ramp row lies in the class of order `k`, with an amplitude built from the class
bounds of the level zero pair and of the coefficients `κ` and `c₂`. -/
private theorem cifb_rampOmega_mem (D : CascadeClasses.Frame) (L : LayerCoeffs) (Y : ℕ → LevelPair)
    {k : ℕ} {A B Cκ C : ℝ} (hCκ : 0 ≤ Cκ) (hC : 0 ≤ C)
    (hV : CascadeClasses.YMem D (fun _ ↦ 1) A (k + 1) (lvV Y 0))
    (hΨ : CascadeClasses.YMem D (fun _ ↦ 1) B (k + 3) (PsiLv L Y 0))
    (hkap : CascadeClasses.TMem D (fun _ ↦ 1) Cκ (k + 1) L.kap)
    (hc2 : CascadeClasses.TMem D (fun _ ↦ 1) C k L.c2) :
    CascadeClasses.YMem D (fun _ ↦ 1)
      (D.piL * (|L.N ^ 2| * (2 ^ (k + 1) * Cκ * B)) + |L.N| * (2 ^ k * C * A)) k
      (SomegaRamp L Y) := by
  have h1 :=
    ((CascadeClasses.YMem.tlift_mul_sharp hkap hCκ hΨ.dd_s.dd_s).const_mul (L.N ^ 2)).dd_t
  have h2 := ((CascadeClasses.YMem.tlift_mul_sharp hc2 hC hV.dd_s).const_mul L.N)
  have hfun : SomegaRamp L Y = fun x ↦ CascadeClasses.dd CascadeClasses.Ltr.t.vec
      (fun y ↦ L.N ^ 2 * (L.kap y.1 * CascadeClasses.dd CascadeClasses.Ltr.s.vec
        (CascadeClasses.dd CascadeClasses.Ltr.s.vec (PsiLv L Y 0)) y)) x
      - L.N * (L.c2 x.1 * CascadeClasses.dd CascadeClasses.Ltr.s.vec (lvV Y 0) x) := by
    funext x
    change CascadeClasses.dd CascadeClasses.Ltr.t.vec (fun y ↦ L.N ^ 2 * L.kap y.1
        * CascadeClasses.dd CascadeClasses.Ltr.s.vec
          (CascadeClasses.dd CascadeClasses.Ltr.s.vec (PsiLv L Y 0)) y) x
        - L.N * L.c2 x.1 * CascadeClasses.dd CascadeClasses.Ltr.s.vec (lvV Y 0) x = _
    rw [mul_assoc]
    have : (fun y : CascadeClasses.P3 ↦ L.N ^ 2 * L.kap y.1
        * CascadeClasses.dd CascadeClasses.Ltr.s.vec
          (CascadeClasses.dd CascadeClasses.Ltr.s.vec (PsiLv L Y 0)) y)
        = fun y ↦ L.N ^ 2 * (L.kap y.1 * CascadeClasses.dd CascadeClasses.Ltr.s.vec
          (CascadeClasses.dd CascadeClasses.Ltr.s.vec (PsiLv L Y 0)) y) := by
      funext y; rw [mul_assoc]
    rw [this]
  rw [hfun]
  exact h1.sub h2

/-- The temperature force rows (the ramp row, the means of the sources of levels `1..J` and the
sources of levels `J+1..2J+4`) lie in a class `YMem` of order `k` with some finite amplitude. -/
private theorem cifb_forceRowsTheta_mem (D : CascadeClasses.Frame) (L : LayerCoeffs) (J : ℕ)
    (Y : ℕ → LevelPair) {k : ℕ} {A B C : ℝ} {As : ℕ → ℝ} (hC : 0 ≤ C) (hAs : ∀ n, 0 ≤ As n)
    (hV : CascadeClasses.YMem D (fun _ ↦ 1) A (k + 1) (lvV Y 0))
    (hΨ : CascadeClasses.YMem D (fun _ ↦ 1) B (k + 1) (PsiLv L Y 0))
    (hc1 : CascadeClasses.TMem D (fun _ ↦ 1) C k L.c1)
    (hS : ∀ n, 1 ≤ n → n ≤ 2 * J + 4 →
      CascadeClasses.YMem D (fun _ ↦ 1) (As n) k (Stheta L (truncLv Y (J + 1)) n)) :
    ∃ Bg : ℝ, 0 ≤ Bg ∧ CascadeClasses.YMem D (fun _ ↦ 1) Bg k
      (CascadeIBddAux.forceRowsTheta L J Y) := by
  have hwt : ∀ t ∈ D.I, (0 : ℝ) ≤ (fun _ : ℝ ↦ (1 : ℝ)) t := fun _ _ ↦ zero_le_one
  have hR := cifb_rampTheta_mem D L Y hC hV hΨ hc1
  have hM : CascadeClasses.YMem D (fun _ ↦ 1) (∑ n ∈ Finset.Icc 1 J, As n) k
      (fun z ↦ ∑ n ∈ Finset.Icc 1 J,
        CascadeClasses.smean (Stheta L (truncLv Y (J + 1)) n) z) := by
    refine CascadeClasses.YMem.sum (Finset.Icc 1 J) As _ (fun _ _ ↦ zero_le_one)
      (fun n _ ↦ hAs n) (fun n hn ↦ ?_)
    have hn := Finset.mem_Icc.1 hn
    exact (hS n hn.1 (by omega)).smean hwt (hAs n)
  have hRem : CascadeClasses.YMem D (fun _ ↦ 1) (∑ g ∈ Finset.Ioc J (2 * J + 4), As g)
      k (fun z ↦ ∑ g ∈ Finset.Ioc J (2 * J + 4), Stheta L (truncLv Y (J + 1)) g z) := by
    refine CascadeClasses.YMem.sum (Finset.Ioc J (2 * J + 4)) As _ (fun _ _ ↦ zero_le_one)
      (fun n _ ↦ hAs n) (fun g hg ↦ ?_)
    have hg' := Finset.mem_Ioc.1 hg
    exact hS g (by omega) hg'.2
  have hall := (hR.add hM).add hRem
  exact ⟨_, hall.amp_nonneg (fun _ _ ↦ ⟨zero_lt_one, le_rfl⟩), hall⟩

/-- The vorticity force rows lie in a class `YMem` of order `k` with some finite amplitude, for
`N ≠ 0` and `σ ≠ 0`. -/
private theorem cifb_forceRowsOmega_mem (D : CascadeClasses.Frame) (L : LayerCoeffs) (J : ℕ)
    (Y : ℕ → LevelPair) {k : ℕ} {A B Cκ C : ℝ} {As : ℕ → ℝ} (hN : L.N ≠ 0) (hσ : L.sigma ≠ 0)
    (hCκ : 0 ≤ Cκ) (hC : 0 ≤ C) (hAs : ∀ n, 0 ≤ As n)
    (hV : CascadeClasses.YMem D (fun _ ↦ 1) A (k + 1) (lvV Y 0))
    (hΨ : CascadeClasses.YMem D (fun _ ↦ 1) B (k + 3) (PsiLv L Y 0))
    (hkap : CascadeClasses.TMem D (fun _ ↦ 1) Cκ (k + 1) L.kap)
    (hc2 : CascadeClasses.TMem D (fun _ ↦ 1) C k L.c2)
    (hS : ∀ n, 1 ≤ n → n ≤ 2 * J + 4 →
      CascadeClasses.YMem D (fun _ ↦ 1) (As n) k (Stomega L (truncLv Y (J + 1)) n)) :
    ∃ Bg : ℝ, 0 ≤ Bg ∧ CascadeClasses.YMem D (fun _ ↦ 1) Bg k
      (CascadeIBddAux.forceRowsOmega L J Y) := by
  have hwt : ∀ t ∈ D.I, (0 : ℝ) ≤ (fun _ : ℝ ↦ (1 : ℝ)) t := fun _ _ ↦ zero_le_one
  have hR := cifb_rampOmega_mem D L Y hCκ hC hV hΨ hkap hc2
  have hSo : ∀ n, 1 ≤ n → n ≤ 2 * J + 4 →
      CascadeClasses.YMem D (fun _ ↦ 1) (|L.N / L.sigma| * As n) k
        (Somega L (truncLv Y (J + 1)) n) := by
    intro n hn1 hn2
    rw [CascadeIBddAux.cb_Somega_eq hN hσ]
    exact (hS n hn1 hn2).const_mul (L.N / L.sigma)
  have hM : CascadeClasses.YMem D (fun _ ↦ 1)
      (∑ n ∈ Finset.Icc 1 J, |L.N / L.sigma| * As n) k
      (fun z ↦ ∑ n ∈ Finset.Icc 1 J,
        CascadeClasses.smean (Somega L (truncLv Y (J + 1)) n) z) := by
    refine CascadeClasses.YMem.sum (Finset.Icc 1 J) _ _ (fun _ _ ↦ zero_le_one)
      (fun n _ ↦ mul_nonneg (abs_nonneg _) (hAs n)) (fun n hn ↦ ?_)
    have hn := Finset.mem_Icc.1 hn
    exact (hSo n hn.1 (by omega)).smean hwt (mul_nonneg (abs_nonneg _) (hAs n))
  have hRem : CascadeClasses.YMem D (fun _ ↦ 1)
      (∑ g ∈ Finset.Ioc J (2 * J + 4), |L.N / L.sigma| * As g) k
      (fun z ↦ ∑ g ∈ Finset.Ioc J (2 * J + 4), Somega L (truncLv Y (J + 1)) g z) := by
    refine CascadeClasses.YMem.sum (Finset.Ioc J (2 * J + 4)) _ _ (fun _ _ ↦ zero_le_one)
      (fun n _ ↦ mul_nonneg (abs_nonneg _) (hAs n)) (fun g hg ↦ ?_)
    have hg' := Finset.mem_Ioc.1 hg
    exact hSo g (by omega) hg'.2
  have hall := (hR.add hM).add hRem
  exact ⟨_, hall.amp_nonneg (fun _ _ ↦ ⟨zero_lt_one, le_rfl⟩), hall⟩

end cascadeLemma_i_forces_bdd_closed.aux

open cascadeLemma_i_forces_bdd_closed.aux in
/-- Lemma 5.3 (i), finite force norms of every order, from Lemma 5.5, Lemma 5.2 (f) and the hatted
frames. Under the cascade hypotheses, `layerFTheta`, `layerE` and each `(layerFu)_j` have finite
`cnormST [0, T*) kk` for every `kk`. -/
theorem cascadeLemma_i_forces_bdd_closed.proof (h55 : LevelExpansionStatement)
    (h52f : ClassAlgebraStatement)
    (hHF : HattedFrameAtExistsClosed) : cascadeLemma_i_forces_bdd_closed := by
  intro W Lc A Cb P B ε Cprime cj CRc
  refine ⟨⟨fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0⟩,
    ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl, fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩,
    fun _ ↦ 0, fun _ ↦ le_rfl, 0, ?_⟩
  intro N1 k S hStd _ _ _ m _ K Θb Ψb L Minv ah bh Sc Y hhyp
  obtain ⟨Mh, Mih, hHat, hcomp⟩ :=
    CascIBddCompAux.casc_i_bdd_c_main hHF W Lc P B ε N1 k S m Cb Cprime cj CRc K Θb Ψb _ _ L Minv
      ah bh Sc Y hhyp
  obtain ⟨hbase, hSc, hpins, -, hset, htin, hagree⟩ := CascIBddUptoAux.casc_i_bdd_data hhyp hHat
  have hmem := casc_i_bdd_m_aux.casc_i_bdd_m_mem h52f W Lc P B ε N1 k S m Cb Cprime cj CRc K Θb
    Ψb _ _ L Minv ah bh Sc Y hStd.skel.valid hhyp
  have hsrc := ForcesAllOrdersMemAux.sources_mem_allOrders h52f W Lc P B ε N1 k S m Cb Cprime cj
    CRc K Θb Ψb _ _ L Minv ah bh Sc Y hStd.skel.valid hhyp
  obtain ⟨Ac, -, hAc1, hcoef⟩ := ForcesCoeffsAllOrdersAux.kap_c1_c2_allOrders hbase hSc hset.data
  have hSc' := hSc
  obtain ⟨⟨ht0, -, hT, hell, -, -⟩, -, -, -, -⟩ := hSc'
  obtain ⟨heθ, heω, hpθ, hpω⟩ :=
    cascadeLemma_i_forces_bdd_upto_closed.aux.fb_pointwise h55 hSc hpins hset
  have hN0 : L.N ≠ 0 := hset.data.N_ne
  have hσ0 : L.sigma ≠ 0 := hset.data.sigma_ne
  intro kk
  classical
  obtain ⟨A0, hV0⟩ := (hmem (kk + 1) 0 (Nat.zero_le _)).1
  obtain ⟨B0, hΨ0⟩ := (hmem (kk + 1) 0 (Nat.zero_le _)).2
  obtain ⟨B3, hΨ3⟩ := (hmem (kk + 3) 0 (Nat.zero_le _)).2
  choose Aθ hAθ using fun n (hn : 1 ≤ n) ↦ (hsrc kk n hn).1
  choose Aω hAω using fun n (hn : 1 ≤ n) ↦ (hsrc kk n hn).2
  obtain ⟨Bθ, hBθ, hGθ⟩ := cifb_forceRowsTheta_mem Sc.toFrame L (J k m) Y
    (As := fun n ↦ if h : 1 ≤ n then Aθ n h else 0) (zero_le_one.trans (hAc1 kk))
    (fun n ↦ by by_cases h : 1 ≤ n <;> simp [h, (hAθ _ _).1])
    hV0 hΨ0 (hcoef kk).2.1
    (fun n hn _ ↦ by rw [dite_eq_left hn]; exact (hAθ n hn).2)
  obtain ⟨Bω, hBω, hGω⟩ := cifb_forceRowsOmega_mem Sc.toFrame L (J k m) Y hN0 hσ0
    (As := fun n ↦ if h : 1 ≤ n then Aω n h else 0) (zero_le_one.trans (hAc1 (kk + 1)))
    (zero_le_one.trans (hAc1 kk)) (fun n ↦ by by_cases h : 1 ≤ n <;> simp [h, (hAω _ _).1])
    hV0 hΨ3 (hcoef (kk + 1)).1 (hcoef kk).2.2
    (fun n hn _ ↦ by rw [dite_eq_left hn]; exact (hAω n hn).2)
  have hvθ : CascadeClasses.Early Sc.toFrame.tin (CascadeIBddAux.forceRowsTheta L (J k m) Y) :=
    fun z hz ↦ hGθ.vanish z hz
  have hvω : CascadeClasses.Early Sc.toFrame.tin (CascadeIBddAux.forceRowsOmega L (J k m) Y) :=
    fun z hz ↦ hGω.vanish z hz
  have hsecθ : ∀ t ∈ Ico 0 S.Tstar, layerFTheta P N1 k S m L Y t
      = fun x ↦ CascadeClasses.natural (N P N1 m) (S.zeta m) (S.Minv m)
          (CascadeIBddAux.forceRowsTheta L (J k m) Y) (t, x) := by
    intro t ht; funext x
    exact natural_congr_of_early heθ hvθ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      (fun z hz1 hz2 ↦ hpθ z hz1 hz2) (hT.symm ▸ ht.2) x
  have hsecω : ∀ t ∈ Ico 0 S.Tstar, layerE P N1 k S m L Y t
      = fun x ↦ CascadeClasses.natural (N P N1 m) (S.zeta m) (S.Minv m)
          (CascadeIBddAux.forceRowsOmega L (J k m) Y) (t, x) := by
    intro t ht; funext x
    exact natural_congr_of_early heω hvω (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      (fun z hz1 hz2 ↦ hpω z hz1 hz2) (hT.symm ▸ ht.2) x
  obtain ⟨cθ, bθ⟩ := hcomp kk Bθ _ hBθ hGθ
  obtain ⟨cω, bω⟩ := hcomp kk Bω _ hBω hGω
  have hθ : Planar.cnormST (Ico 0 S.Tstar) kk (layerFTheta P N1 k S m L Y) < ⊤ := by
    rw [SpaceTimeNormFacts.lem_5_8_bound_cnormST_congr hsecθ kk]
    exact CascIBddUptoAux.casc_i_bdd_finite htin hagree hGθ bθ
  have hω : Planar.cnormST (Ico 0 S.Tstar) kk (layerE P N1 k S m L Y) < ⊤ := by
    rw [SpaceTimeNormFacts.lem_5_8_bound_cnormST_congr hsecω kk]
    exact CascIBddUptoAux.casc_i_bdd_finite htin hagree hGω bω
  have hMih : ContDiffOn ℝ ∞ Mih (Ioo 0 S.Tstar) := hHat.2.1
  have hMih' : ContDiffOn ℝ ∞ Mih Sc.toFrame.cdom := by
    change ContDiffOn ℝ ∞ Mih (Ioo Sc.toFrame.t0 Sc.toFrame.Tstar); rw [ht0, hT]; exact hMih
  have hζh := CascadeIForcesRegAux.cd_covecVec hMih' (S.p m)
  have hnat := contDiffOn_natural_of_early (N := N P N1 m) Sc.toFrame.t0_lt_tin
    hGω.smooth hvω hζh hMih'
  have hagI : ∀ t ∈ Ico Sc.toFrame.tin Sc.toFrame.Tstar,
      S.zeta m t = covec (Mih t) (S.p m) ∧ S.Minv m t = Mih t := by
    intro t ht; rw [htin, hT] at ht; exact hagree t ht
  have hEcd : ContDiffOn ℝ kk (fun z : ℝ × R2 ↦ layerE P N1 k S m L Y z.1 z.2)
      (Ico 0 S.Tstar ×ˢ univ) := by
    have hnat' : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ CascadeClasses.natural (N P N1 m)
        (fun t ↦ covec (Mih t) (S.p m)) Mih (CascadeIBddAux.forceRowsOmega L (J k m) Y)
          (z.1, z.2)) (Iio S.Tstar ×ˢ (univ : Set R2)) := by rw [← hT]; exact hnat
    refine (contDiffOn_Ico_of_congr hnat' (fun t ht x ↦ ?_)).of_le (by exact_mod_cast le_top)
    change CascadeClasses.natural (N P N1 m) (S.zeta m) (S.Minv m) _ (t, x) = _
    exact natural_congr_of_early heω hvω (fun t ht ↦ (hagI t ht).1) (fun t ht ↦ (hagI t ht).2)
      (fun z hz1 hz2 ↦ hpω z hz1 hz2) (hT.symm ▸ ht) x
  have hEsupp := CascadeIForcesStageAux.layerE_zero_off_quarter hhyp.1 hset htin hell
  have h7 := ((hbase.h7 kk).2 (layerE P N1 k S m L Y) hEcd hEsupp).2.2
  refine ⟨hθ, hω, fun j ↦ ?_⟩
  exact lt_of_le_of_lt (h7 j) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hω)

end AffineCore.Cascade
