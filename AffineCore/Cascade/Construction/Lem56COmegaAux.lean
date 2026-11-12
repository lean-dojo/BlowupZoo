/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Cascade.Construction.Lem55Kit
import AffineCore.Cascade.Construction.Lem56CLevel12Aux
import AffineCore.Cascade.Construction.Lem56CMeansAux

public import AffineCore.Cascade.Construction.Lem56COpsAux
import AffineCore.Cascade.Construction.Lem56CSumsAux
import AffineCore.Cascade.Construction.Lem56CSupportAux

/-!
# The `s` mean of the vorticity source

Part C of Lemma 5.6 for the vorticity: the `s` means of `termU1`, `termU2` and `termU3` vanish, the
mean of `termU4` is `N dperp p` of the fast flux `fluxOmega1`, and the mean of `termU5` is the slow
divergence of the flux `fluxOmega2`. Together, the mean of the vorticity source is
`N dperp p fluxOmega1 + ∂_(a_0) fluxOmega2_0 + ∂_(a_1) fluxOmega2_1` (`lem_5_6_C_asm_smean_Somega`).
-/

public section

noncomputable section
open Real Set
open scoped ContDiff Topology

namespace AffineCore.Construction.Cascade.SourceMeans

open AffineCore.CascadeClasses

/-- `termU1` has zero `s` mean on the slab. -/
private theorem lem_5_6_C_asm_smean_termU1 {D : Frame} (L : Cascade.LayerCoeffs)
    {Y : ℕ → Cascade.LevelPair} (hk : ContDiffOn ℝ ∞ L.kinv D.cdom)
    (hcp : ∀ k, ContDiffOn ℝ ∞ (L.cp k) D.cdom)
    (hW : ∀ j, ContDiffOn ℝ ∞ (Cascade.lvW Y j) D.slab) (hWp : ∀ j, SPeriodic (Cascade.lvW Y j))
    (n : ℕ) {z : P3} (hz : z ∈ D.slab) : smean (Cascade.termU1 L Y n) z = 0 := by
  have hU := D.isOpen_slab
  have hUs := D.sCyl_slab
  have hΨ := lem_5_6_C_asm_PsiLv_smooth L hk hW (n - 1)
  have hΨp := lem_5_6_C_asm_PsiLv_periodic L hWp (n - 1)
  rw [lem_5_6_C_asm_termU1_def]
  refine lem_5_6_C_smean_dd_eq_zero hU hUs
    (contDiffOn_const.mul (GradedSumCalculus.contDiffOn_D1 hcp hΨ))
    (lem_5_6_C_sPeriodic_tcoeff_mul (fun _ ↦ L.N) (lem_5_6_C_lvl_D1_periodic L.cp hΨp))
    (fun x hx ↦ ?_) _ hz
  exact lem_5_6_C_smean_sIndep_mul_eq_zero (fun _ _ ↦ rfl)
    (lem_5_6_C_smean_D1_eq_zero hU hUs L.cp hΨ hΨp hx)

/-- `termU2` has zero `s` mean on the slab at every level. -/
private theorem lem_5_6_C_asm_smean_termU2 {D : Frame} (L : Cascade.LayerCoeffs)
    {Y : ℕ → Cascade.LevelPair} (hk : ContDiffOn ℝ ∞ L.kinv D.cdom)
    (hCm : ∀ k l, ContDiffOn ℝ ∞ (L.Cm k l) D.cdom)
    (hW : ∀ j, ContDiffOn ℝ ∞ (Cascade.lvW Y j) D.slab) (hWp : ∀ j, SPeriodic (Cascade.lvW Y j))
    {z : P3} (hz : z ∈ D.slab) : ∀ n, smean (Cascade.termU2 L Y n) z = 0
  | 0 => by rw [lem_5_6_C_asm_termU2_zero]; exact smean_zero z
  | 1 => by rw [lem_5_6_C_asm_termU2_one]; exact smean_zero z
  | n + 2 => by
    have hU := D.isOpen_slab
    have hUs := D.sCyl_slab
    have hΨ := lem_5_6_C_asm_PsiLv_smooth L hk hW n
    have hΨp := lem_5_6_C_asm_PsiLv_periodic L hWp n
    rw [lem_5_6_C_asm_termU2_add_two]
    exact lem_5_6_C_smean_dd_eq_zero hU hUs (GradedSumCalculus.contDiffOn_DeltaM hCm hΨ)
      (lem_5_6_C_asm_DeltaM_periodic L.Cm hΨp)
      (fun x hx ↦ lem_5_6_C_smean_DeltaM_eq_zero hU hUs L.Cm hΨ hΨp
        (fun y hy ↦ lem_5_6_C_asm_PsiLv_mean_zero L hW hWp n hy) hx) _ hz

/-- `termU3` has zero `s` mean on the slab when the temperatures have zero mean. -/
private theorem lem_5_6_C_asm_smean_termU3 {D : Frame} (L : Cascade.LayerCoeffs)
    {Y : ℕ → Cascade.LevelPair} (hV : ∀ j, ContDiffOn ℝ ∞ (Cascade.lvV Y j) D.slab)
    (hVp : ∀ j, SPeriodic (Cascade.lvV Y j))
    (hVm : ∀ j, ∀ x ∈ D.slab, smean (Cascade.lvV Y j) x = 0) (n : ℕ) {z : P3} (hz : z ∈ D.slab) :
    smean (Cascade.termU3 L Y n) z = 0 := by
  rw [lem_5_6_C_asm_termU3_def, smean_neg,
    lem_5_6_C_smean_coeff_grad_eq_zero D.isOpen_slab D.sCyl_slab L.e1t (hV _) (hVp _) (hVm _) hz,
    neg_zero]

/-- On the slab the `s` mean of `termU4` is `N dperp p fluxOmega1`. -/
private theorem lem_5_6_C_asm_smean_termU4 {D : Frame} (L : Cascade.LayerCoeffs)
    {Y : ℕ → Cascade.LevelPair} (hk : ContDiffOn ℝ ∞ L.kinv D.cdom)
    (hkap : ContDiffOn ℝ ∞ L.kap D.cdom) (hcp : ∀ k, ContDiffOn ℝ ∞ (L.cp k) D.cdom)
    (hCm : ∀ k l, ContDiffOn ℝ ∞ (L.Cm k l) D.cdom)
    (hW : ∀ j, ContDiffOn ℝ ∞ (Cascade.lvW Y j) D.slab) (hWp : ∀ j, SPeriodic (Cascade.lvW Y j))
    (n : ℕ) {z : P3} (hz : z ∈ D.slab) :
    smean (Cascade.termU4 L Y n) z = L.N * dperp L.p (Cascade.fluxOmega1 L Y n) z := by
  have hU := D.isOpen_slab
  have hUs := D.sCyl_slab
  have hΨ := lem_5_6_C_asm_PsiLv_smooth L hk hW
  have hΨp := lem_5_6_C_asm_PsiLv_periodic L hWp
  have hZq := lem_5_6_C_asm_Zq_smooth L hk hkap hcp hCm hW
  have hZqp := lem_5_6_C_asm_Zq_periodic L hWp
  have hZf := lem_5_6_C_asm_Zflat_smooth L hk hcp hCm hW
  rw [lem_5_6_C_asm_termU4_def, lem_5_6_C_asm_fluxOmega1_def, smean_sIndep_mul (fun _ _ ↦ rfl)]
  congr 1
  rw [lem_5_6_C_smean_sum_Js hU hUs L.p (Finset.range n) (fun i _ ↦ hΨ i) (fun i _ ↦ hZq _)
    (fun i _ ↦ hΨp i) (fun i _ ↦ hZqp _) hz]
  unfold dperp
  refine dd_congr hU (fun y hy ↦ ?_) _ hz
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; rfl
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  show ∑ i ∈ Finset.range (m + 1), smean (fun w ↦ dd Ltr.s.vec (Cascade.PsiLv L Y i) w
      * Cascade.Zq L Y (m + 1 - 1 - i) w) y
    = ∑ i ∈ Finset.range (m + 1), smean (fun w ↦ dd Ltr.s.vec (Cascade.PsiLv L Y i) w
      * Cascade.Zflat L Y (m + 1 - 1 - i) w) y
  simp only [Nat.add_sub_cancel]
  have e : ∀ i ∈ Finset.range (m + 1),
      smean (fun w ↦ dd Ltr.s.vec (Cascade.PsiLv L Y i) w * Cascade.Zq L Y (m - i) w) y
        = smean (fun w ↦ (L.N ^ 2 * L.kap w.1) * (dd Ltr.s.vec (Cascade.PsiLv L Y i) w
            * dd Ltr.s.vec (dd Ltr.s.vec (Cascade.PsiLv L Y (m - i))) w)) y
          + smean (fun w ↦ dd Ltr.s.vec (Cascade.PsiLv L Y i) w
            * Cascade.Zflat L Y (m - i) w) y := by
    intro i _
    have hfun : (fun w ↦ dd Ltr.s.vec (Cascade.PsiLv L Y i) w * Cascade.Zq L Y (m - i) w)
        = fun w ↦ (L.N ^ 2 * L.kap w.1) * (dd Ltr.s.vec (Cascade.PsiLv L Y i) w
            * dd Ltr.s.vec (dd Ltr.s.vec (Cascade.PsiLv L Y (m - i))) w)
          + dd Ltr.s.vec (Cascade.PsiLv L Y i) w * Cascade.Zflat L Y (m - i) w := by
      funext w
      simp only [lem_5_6_C_asm_Zq_def]
      ring
    have hc1 : ContDiffOn ℝ ∞ (fun w ↦ (L.N ^ 2 * L.kap w.1)
        * (dd Ltr.s.vec (Cascade.PsiLv L Y i) w
          * dd Ltr.s.vec (dd Ltr.s.vec (Cascade.PsiLv L Y (m - i))) w)) D.slab :=
      (contDiffOn_const.mul (contDiffOn_tlift hkap)).mul ((contDiffOn_dd hU (hΨ i) _).mul
        (contDiffOn_dd hU (contDiffOn_dd hU (hΨ _) _) _))
    have hc2 : ContDiffOn ℝ ∞ (fun w ↦ dd Ltr.s.vec (Cascade.PsiLv L Y i) w
        * Cascade.Zflat L Y (m - i) w) D.slab := (contDiffOn_dd hU (hΨ i) _).mul (hZf _)
    rw [hfun, smean_add (sliceCont_of_contDiffOn hUs hc1 hy) (sliceCont_of_contDiffOn hUs hc2 hy)]
  rw [Finset.sum_congr rfl e, Finset.sum_add_distrib,
    CarrierCancellation.lem_5_6_C_carrier_sym_sIndep hU hUs
      (h := fun i ↦ dd Ltr.s.vec (Cascade.PsiLv L Y i)) (c := fun w ↦ L.N ^ 2 * L.kap w.1)
      (fun _ _ ↦ rfl) m (fun i _ ↦ contDiffOn_dd hU (hΨ i) _) (fun i _ ↦ (hΨp i).dd _) hy,
    zero_add]

/-- A slow derivative commutes with `∂_s²` for a smooth function on an open set. -/
private theorem lem_5_6_C_asm_dd_a_dd_s_dd_s {U : Set P3} (hU : IsOpen U) {φ : P3 → ℝ}
    (hφ : ContDiffOn ℝ ∞ φ U) (k : Fin 2) {x : P3} (hx : x ∈ U) :
    dd (Ltr.a k).vec (dd Ltr.s.vec (dd Ltr.s.vec φ)) x
      = dd Ltr.s.vec (dd Ltr.s.vec (dd (Ltr.a k).vec φ)) x := by
  rw [lem_5_6_C_dd_comm hU (contDiffOn_dd hU hφ _) _ _ hx]
  exact dd_congr hU (lem_5_6_C_dd_comm_eqOn hU hφ _ _) _ hx

/-- On the slab, the slow derivative of `Zq` is `N² kap ∂_s²` of the slow derivative of `Ψ` plus the
slow derivative of `Zflat`. -/
private theorem lem_5_6_C_asm_dd_a_Zq {D : Frame} (L : Cascade.LayerCoeffs)
    {Y : ℕ → Cascade.LevelPair}
    (hk : ContDiffOn ℝ ∞ L.kinv D.cdom) (hkap : ContDiffOn ℝ ∞ L.kap D.cdom)
    (hcp : ∀ k, ContDiffOn ℝ ∞ (L.cp k) D.cdom) (hCm : ∀ k l, ContDiffOn ℝ ∞ (L.Cm k l) D.cdom)
    (hW : ∀ j, ContDiffOn ℝ ∞ (Cascade.lvW Y j) D.slab) (q : ℕ) (k : Fin 2) {y : P3}
    (hy : y ∈ D.slab) :
    dd (Ltr.a k).vec (Cascade.Zq L Y q) y = L.N ^ 2 * L.kap y.1
      * dd Ltr.s.vec (dd Ltr.s.vec (dd (Ltr.a k).vec (Cascade.PsiLv L Y q))) y
        + dd (Ltr.a k).vec (Cascade.Zflat L Y q) y := by
  have hU := D.isOpen_slab
  have hΨ := lem_5_6_C_asm_PsiLv_smooth L hk hW q
  have hS : DifferentiableAt ℝ (dd Ltr.s.vec (dd Ltr.s.vec (Cascade.PsiLv L Y q))) y :=
    differentiableAt_of_contDiffOn hU (contDiffOn_dd hU (contDiffOn_dd hU hΨ _) _) hy
  have hK : ContDiffOn ℝ ∞ (fun t ↦ L.N ^ 2 * L.kap t) D.cdom := contDiffOn_const.mul hkap
  have hKd : DifferentiableAt ℝ (fun t ↦ L.N ^ 2 * L.kap t) y.1 :=
    (hK.contDiffAt (D.isOpen_cdom.mem_nhds hy)).differentiableAt (by simp)
  have hKl : DifferentiableAt ℝ (tlift fun t ↦ L.N ^ 2 * L.kap t) y :=
    differentiableAt_of_contDiffOn hU (contDiffOn_tlift hK) hy
  have hZ : DifferentiableAt ℝ (Cascade.Zflat L Y q) y :=
    differentiableAt_of_contDiffOn hU (lem_5_6_C_asm_Zflat_smooth L hk hcp hCm hW q) hy
  rw [lem_5_6_C_asm_Zq_def]
  change dd (Ltr.a k).vec (fun x ↦ (tlift fun t ↦ L.N ^ 2 * L.kap t) x
      * dd Ltr.s.vec (dd Ltr.s.vec (Cascade.PsiLv L Y q)) x + Cascade.Zflat L Y q x) y = _
  rw [dd_add' (φ := fun x ↦ tlift (fun t ↦ L.N ^ 2 * L.kap t) x
      * dd Ltr.s.vec (dd Ltr.s.vec (Cascade.PsiLv L Y q)) x) (hKl.mul hS) hZ,
    lem_5_6_C_dd_mul hKl hS, dd_tlift hKd, lem_5_6_C_asm_dd_a_dd_s_dd_s hU hΨ k hy]
  simp [tlift, Ltr.vec]

/-- On the slab the `s` mean of `termU5` is the slow divergence of the flux `fluxOmega2`. -/
private theorem lem_5_6_C_asm_smean_termU5 {D : Frame} (L : Cascade.LayerCoeffs)
    {Y : ℕ → Cascade.LevelPair} (hk : ContDiffOn ℝ ∞ L.kinv D.cdom)
    (hkap : ContDiffOn ℝ ∞ L.kap D.cdom) (hcp : ∀ k, ContDiffOn ℝ ∞ (L.cp k) D.cdom)
    (hCm : ∀ k l, ContDiffOn ℝ ∞ (L.Cm k l) D.cdom)
    (hW : ∀ j, ContDiffOn ℝ ∞ (Cascade.lvW Y j) D.slab) (hWp : ∀ j, SPeriodic (Cascade.lvW Y j))
    (n : ℕ) {z : P3} (hz : z ∈ D.slab) :
    smean (Cascade.termU5 L Y n) z = dd (Ltr.a 0).vec (Cascade.fluxOmega2 L Y n 0) z
      + dd (Ltr.a 1).vec (Cascade.fluxOmega2 L Y n 1) z := by
  have hU := D.isOpen_slab
  have hUs := D.sCyl_slab
  have hΨ := lem_5_6_C_asm_PsiLv_smooth L hk hW
  have hΨp := lem_5_6_C_asm_PsiLv_periodic L hWp
  have hZf := lem_5_6_C_asm_Zflat_smooth L hk hcp hCm hW
  rw [lem_5_6_C_asm_termU5_def, lem_5_6_C_asm_fluxOmega2_zero, lem_5_6_C_asm_fluxOmega2_one,
    ← lem_5_6_C_smean_sum_brA hU hUs (Finset.range (n - 1)) (fun i _ ↦ hΨ i)
      (fun i _ ↦ hZf _) hz]
  rcases Nat.lt_or_ge n 2 with hn | hn
  · have h0 : n - 1 = 0 := by omega
    simp [h0]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  change smean (fun y ↦ ∑ i ∈ Finset.range (m + 2 - 1),
      brA (Cascade.PsiLv L Y i) (Cascade.Zq L Y (m + 2 - 2 - i)) y) z
    = smean (fun y ↦ ∑ i ∈ Finset.range (m + 2 - 1),
      brA (Cascade.PsiLv L Y i) (Cascade.Zflat L Y (m + 2 - 2 - i)) y) z
  simp only [Nat.add_sub_cancel, show m + 2 - 1 = m + 1 by omega]
  set f0 : ℕ → P3 → ℝ := fun j ↦ dd (Ltr.a 0).vec (Cascade.PsiLv L Y j) with hf0
  set f1 : ℕ → P3 → ℝ := fun j ↦ dd (Ltr.a 1).vec (Cascade.PsiLv L Y j) with hf1
  have hf0s : ∀ j, ContDiffOn ℝ ∞ (f0 j) D.slab := fun j ↦ contDiffOn_dd hU (hΨ j) _
  have hf1s : ∀ j, ContDiffOn ℝ ∞ (f1 j) D.slab := fun j ↦ contDiffOn_dd hU (hΨ j) _
  have e : EqOn (fun y ↦ ∑ i ∈ Finset.range (m + 1),
        brA (Cascade.PsiLv L Y i) (Cascade.Zq L Y (m - i)) y)
      (fun y ↦ (L.N ^ 2 * L.kap y.1) * (∑ i ∈ Finset.range (m + 1),
          (-(f1 i y * dd Ltr.s.vec (dd Ltr.s.vec (f0 (m - i))) y)
            + f0 i y * dd Ltr.s.vec (dd Ltr.s.vec (f1 (m - i))) y))
        + ∑ i ∈ Finset.range (m + 1),
          brA (Cascade.PsiLv L Y i) (Cascade.Zflat L Y (m - i)) y) D.slab := by
    intro y hy
    beta_reduce
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ ↦ ?_)
    simp only [brA, lem_5_6_C_asm_dd_a_Zq L hk hkap hcp hCm hW (m - i) _ hy, hf0, hf1]
    ring
  have hcar : ContDiffOn ℝ ∞ (fun y ↦ ∑ i ∈ Finset.range (m + 1),
      (-(f1 i y * dd Ltr.s.vec (dd Ltr.s.vec (f0 (m - i))) y)
        + f0 i y * dd Ltr.s.vec (dd Ltr.s.vec (f1 (m - i))) y)) D.slab :=
    ContDiffOn.sum (fun i _ ↦ ((hf1s i).mul (contDiffOn_dd hU (contDiffOn_dd hU (hf0s _) _)
      _)).neg.add ((hf0s i).mul (contDiffOn_dd hU (contDiffOn_dd hU (hf1s _) _) _)))
  have hbr : ContDiffOn ℝ ∞ (fun y ↦ ∑ i ∈ Finset.range (m + 1),
      brA (Cascade.PsiLv L Y i) (Cascade.Zflat L Y (m - i)) y) D.slab :=
    ContDiffOn.sum (fun i _ ↦ ((hf1s i).mul (contDiffOn_dd hU (hZf _) _)).neg.add
      ((hf0s i).mul (contDiffOn_dd hU (hZf _) _)))
  rw [smean_congr hUs e hz,
    smean_add (lem_5_6_C_sliceCont_sIndep_mul
      (lem_5_6_C_tcoeff_sIndep fun t ↦ L.N ^ 2 * L.kap t)
      (sliceCont_of_contDiffOn hUs hcar hz)) (sliceCont_of_contDiffOn hUs hbr hz),
    smean_sIndep_mul (lem_5_6_C_tcoeff_sIndep fun t ↦ L.N ^ 2 * L.kap t),
    lem_5_6_C_smean_sum _ (fun i _ ↦ sliceCont_of_contDiffOn hUs (((hf1s i).mul
      (contDiffOn_dd hU (contDiffOn_dd hU (hf0s _) _) _)).neg.add ((hf0s i).mul
      (contDiffOn_dd hU (contDiffOn_dd hU (hf1s _) _) _))) hz),
    CarrierCancellation.lem_5_6_C_carrier_U5 hU hUs m (fun i _ ↦ hf0s i) (fun i _ ↦ hf1s i)
      (fun i _ ↦ (hΨp i).dd _) (fun i _ ↦ (hΨp i).dd _) hz, mul_zero, zero_add]

/-- On the slab the `s` mean of the vorticity source of level `n` is `N dperp p fluxOmega1` plus the
slow divergence of `fluxOmega2`, for a smooth `s` periodic family with temperatures of zero mean. -/
theorem lem_5_6_C_asm_smean_Somega {D : Frame} (L : Cascade.LayerCoeffs)
    {Y : ℕ → Cascade.LevelPair} (hk : ContDiffOn ℝ ∞ L.kinv D.cdom)
    (hkap : ContDiffOn ℝ ∞ L.kap D.cdom) (hcp : ∀ k, ContDiffOn ℝ ∞ (L.cp k) D.cdom)
    (hCm : ∀ k l, ContDiffOn ℝ ∞ (L.Cm k l) D.cdom) (he : ∀ k, ContDiffOn ℝ ∞ (L.e1t k) D.cdom)
    (hV : ∀ j, ContDiffOn ℝ ∞ (Cascade.lvV Y j) D.slab) (hVp : ∀ j, SPeriodic (Cascade.lvV Y j))
    (hVm : ∀ j, ∀ x ∈ D.slab, smean (Cascade.lvV Y j) x = 0)
    (hW : ∀ j, ContDiffOn ℝ ∞ (Cascade.lvW Y j) D.slab) (hWp : ∀ j, SPeriodic (Cascade.lvW Y j))
    (n : ℕ) {z : P3} (hz : z ∈ D.slab) :
    smean (Cascade.Somega L Y n) z = L.N * dperp L.p (Cascade.fluxOmega1 L Y n) z
      + (dd (Ltr.a 0).vec (Cascade.fluxOmega2 L Y n 0) z
        + dd (Ltr.a 1).vec (Cascade.fluxOmega2 L Y n 1) z) := by
  have hU := D.isOpen_slab
  have hUs := D.sCyl_slab
  have hΨ := lem_5_6_C_asm_PsiLv_smooth L hk hW
  have hZq := lem_5_6_C_asm_Zq_smooth L hk hkap hcp hCm hW
  have h1 : ContDiffOn ℝ ∞ (Cascade.termU1 L Y n) D.slab := by
    rw [lem_5_6_C_asm_termU1_def]
    exact contDiffOn_dd hU (contDiffOn_const.mul (GradedSumCalculus.contDiffOn_D1 hcp (hΨ _))) _
  have h2 : ∀ m, ContDiffOn ℝ ∞ (Cascade.termU2 L Y m) D.slab
    | 0 => by rw [lem_5_6_C_asm_termU2_zero]; exact contDiffOn_const
    | 1 => by rw [lem_5_6_C_asm_termU2_one]; exact contDiffOn_const
    | m + 2 => by
      rw [lem_5_6_C_asm_termU2_add_two]
      exact contDiffOn_dd hU (GradedSumCalculus.contDiffOn_DeltaM hCm (hΨ _)) _
  have h3 : ContDiffOn ℝ ∞ (Cascade.termU3 L Y n) D.slab := by
    rw [lem_5_6_C_asm_termU3_def]
    exact (((contDiffOn_tlift (he 0)).mul (contDiffOn_dd hU (hV _) _)).add
      ((contDiffOn_tlift (he 1)).mul (contDiffOn_dd hU (hV _) _))).neg
  have h4 : ContDiffOn ℝ ∞ (Cascade.termU4 L Y n) D.slab := by
    rw [lem_5_6_C_asm_termU4_def]
    refine contDiffOn_const.mul (ContDiffOn.sum (fun i _ ↦ ?_))
    exact ((contDiffOn_dd hU (hΨ i) _).mul (contDiffOn_dd hU (hZq _) _)).sub
      ((contDiffOn_dd hU (hZq _) _).mul (contDiffOn_dd hU (hΨ i) _))
  have h5 : ContDiffOn ℝ ∞ (Cascade.termU5 L Y n) D.slab := by
    rw [lem_5_6_C_asm_termU5_def]
    refine ContDiffOn.sum (fun i _ ↦ ?_)
    exact ((contDiffOn_dd hU (hΨ i) _).mul (contDiffOn_dd hU (hZq _) _)).neg.add
      ((contDiffOn_dd hU (hΨ i) _).mul (contDiffOn_dd hU (hZq _) _))
  have s1 := sliceCont_of_contDiffOn hUs h1 hz
  have s12 : SliceCont (fun x ↦ Cascade.termU1 L Y n x + Cascade.termU2 L Y n x) z :=
    s1.add (sliceCont_of_contDiffOn hUs (h2 n) hz)
  have s123 : SliceCont (fun x ↦ Cascade.termU1 L Y n x + Cascade.termU2 L Y n x
      + Cascade.termU3 L Y n x) z := s12.add (sliceCont_of_contDiffOn hUs h3 hz)
  have s1234 : SliceCont (fun x ↦ Cascade.termU1 L Y n x + Cascade.termU2 L Y n x
      + Cascade.termU3 L Y n x + Cascade.termU4 L Y n x) z :=
    s123.add (sliceCont_of_contDiffOn hUs h4 hz)
  change smean (fun x ↦ Cascade.termU1 L Y n x + Cascade.termU2 L Y n x
    + Cascade.termU3 L Y n x + Cascade.termU4 L Y n x + Cascade.termU5 L Y n x) z = _
  rw [smean_add s1234 (sliceCont_of_contDiffOn hUs h5 hz),
    smean_add s123 (sliceCont_of_contDiffOn hUs h4 hz),
    smean_add s12 (sliceCont_of_contDiffOn hUs h3 hz),
    smean_add s1 (sliceCont_of_contDiffOn hUs (h2 n) hz),
    lem_5_6_C_asm_smean_termU1 L hk hcp hW hWp n hz,
    lem_5_6_C_asm_smean_termU2 L hk hCm hW hWp hz n,
    lem_5_6_C_asm_smean_termU3 L hV hVp hVm n hz,
    lem_5_6_C_asm_smean_termU4 L hk hkap hcp hCm hW hWp n hz,
    lem_5_6_C_asm_smean_termU5 L hk hkap hcp hCm hW hWp n hz, zero_add, zero_add, zero_add]

end AffineCore.Construction.Cascade.SourceMeans
