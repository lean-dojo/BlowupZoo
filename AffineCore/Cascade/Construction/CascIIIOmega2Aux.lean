/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Cascade.Construction.Lem55Kit

public import AffineCore.Cascade.Statement.Main
import AffineCore.Cascade.Construction.CascIIIOmega2InAux
import AffineCore.Cascade.Construction.Lem56CSettingAux
import CAS.CEGA

/-!
# The mean of the vorticity source at level two

The `s` mean of the vorticity source of level two does not vanish: by part C of Lemma 5.6 it is
`N dperp p` of the mean of `∂_s Ψ_0 · N D1 cp Ψ_0`, the row `casc_iii_o2_row`, which does not depend
on `s`. `casc_iii_o2_main` puts it in the class `YMem` with amplitude
`casc_iii_o2_M2of · Ystar² piL ℓ⁻² σ⁻²` at every order `kk ≤ k_m`, which the mean row bound turns
into `N^(-31/20)`.
-/

public section

noncomputable section
open Real Set
open scoped ContDiff Topology
open BoussinesqBlowup (R2)

namespace AffineCore.Construction.Cascade.CascIIIOmega2Aux

open AffineCore.CascadeClasses
open AffineCore.Construction.Cascade.SourceMeans

/-- The row `N smean (dperp p (∂_s Ψ · N D1 cp Ψ))`. -/
def casc_iii_o2_row (N : ℝ) (p : R2) (cp : Fin 2 → ℝ → ℝ) (Ψ : P3 → ℝ) : P3 → ℝ :=
  fun z ↦ N * smean (dd (dirA (Mat2.perp p)) (fun y ↦ dd Ltr.s.vec Ψ y * (N * D1 cp Ψ y))) z

/-- The row does not depend on `s`. -/
private theorem casc_iii_o2_row_sIndep (N : ℝ) (p : R2) (cp : Fin 2 → ℝ → ℝ) (Ψ : P3 → ℝ) :
    SIndep (casc_iii_o2_row N p cp Ψ) := fun x σ ↦ by rfl

/-- `D1 cp Ψ` lies in `YMem` at order `n + 1` with amplitude `2^(n+3) Acp ℓ⁻¹ A` when `Ψ` lies in
`YMem` at order `n + 3` with amplitude `A` and the coefficients `cp` in the time class with
amplitude `Acp`. -/
private theorem casc_iii_o2_D1_mem {D : Frame} {cp : Fin 2 → ℝ → ℝ} {Ψ : P3 → ℝ} {A Acp : ℝ} {n : ℕ}
    (hAcp : 0 ≤ Acp) (hΨ : YMem D (fun _ ↦ 1) A (n + 3) Ψ)
    (hcp : ∀ j, TMem D (fun _ ↦ 1) Acp (n + 3) (cp j)) :
    YMem D (fun _ ↦ 1) (2 ^ (n + 3) * Acp * D.ell⁻¹ * A) (n + 1) (D1 cp Ψ) := by
  have hs : YMem D (fun _ ↦ 1) A (n + 2) (dd Ltr.s.vec Ψ) := hΨ.dd_s
  have ha : ∀ j, YMem D (fun _ ↦ 1) (D.ell⁻¹ * A) (n + 1)
      (dd (Ltr.a j).vec (dd Ltr.s.vec Ψ)) := fun j ↦ hs.dd_a j
  have hc : ∀ j, YMem D (fun _ ↦ 1) (2 ^ (n + 1) * Acp * (D.ell⁻¹ * A)) (n + 1)
      (fun x ↦ cp j x.1 * dd (Ltr.a j).vec (dd Ltr.s.vec Ψ) x) :=
    fun j ↦ YMem.tlift_mul_sharp ((hcp j).mono (fun _ _ ↦ zero_le_one) le_rfl (by omega)) hAcp
      (ha j)
  have hsum := ((hc 0).add (hc 1)).const_mul 2
  have hfun : (fun x ↦ 2 * ((fun x ↦ cp 0 x.1 * dd (Ltr.a 0).vec (dd Ltr.s.vec Ψ) x) x
      + (fun x ↦ cp 1 x.1 * dd (Ltr.a 1).vec (dd Ltr.s.vec Ψ) x) x)) = D1 cp Ψ := by rfl
  rw [hfun] at hsum
  refine hsum.mono (fun _ _ ↦ zero_le_one) (le_of_eq ?_) le_rfl
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  ring

/-- The row lies in `YMem` at order `n` with amplitude `2^(2n+5) N² A² Acp ℓ⁻²`. -/
private theorem casc_iii_o2_row_mem {D : Frame} {p : R2} (hp : ∀ i, |p i| ≤ 1) (N : ℝ)
    {cp : Fin 2 → ℝ → ℝ} {Ψ : P3 → ℝ} {A Acp : ℝ} {n : ℕ} (hA : 0 ≤ A) (hAcp : 0 ≤ Acp)
    (hΨ : YMem D (fun _ ↦ 1) A (n + 3) Ψ) (hcp : ∀ j, TMem D (fun _ ↦ 1) Acp (n + 3) (cp j)) :
    YMem D (fun _ ↦ 1) (2 ^ (2 * n + 5) * N ^ 2 * A ^ 2 * Acp * D.ell⁻¹ ^ 2) n
      (casc_iii_o2_row N p cp Ψ) := by
  have hl := D.ellInv_pos.le
  have hs : YMem D (fun _ ↦ 1) A (n + 1) (dd Ltr.s.vec Ψ) :=
    hΨ.dd_s.mono (fun _ _ ↦ zero_le_one) le_rfl (by omega)
  have hD := (casc_iii_o2_D1_mem hAcp hΨ hcp).const_mul N
  have hprod := hs.toYBnd.sharp_mul_sharp hD hA
  have hdd := hprod.dd_dirA (Mat2.perp p)
  have hsm := (hdd.smean (fun _ _ ↦ zero_le_one) ?_).const_mul N
  · refine hsm.mono (fun _ _ ↦ zero_le_one) ?_ le_rfl
    have hpp : |Mat2.perp p 0| + |Mat2.perp p 1| ≤ 2 := by
      rw [perp_apply_zero, perp_apply_one, abs_neg]
      linarith [hp 0, hp 1]
    calc |N| * ((|Mat2.perp p 0| + |Mat2.perp p 1|) * D.ell⁻¹
          * (2 ^ (n + 1) * A * (|N| * (2 ^ (n + 3) * Acp * D.ell⁻¹ * A))))
        ≤ |N| * (2 * D.ell⁻¹ * (2 ^ (n + 1) * A * (|N| * (2 ^ (n + 3) * Acp * D.ell⁻¹ * A)))) := by
          gcongr
      _ = 2 ^ (2 * n + 5) * N ^ 2 * A ^ 2 * Acp * D.ell⁻¹ ^ 2 := by rw [← sq_abs N]; ring
  · positivity

/-- On the slab, the `s` mean of the vorticity source of level two is the row built from the stream
function of level zero. -/
private theorem casc_iii_o2_row_eq {D : Frame} (L : Cascade.LayerCoeffs) {Y : ℕ → Cascade.LevelPair}
    (hk : ContDiffOn ℝ ∞ L.kinv D.cdom) (hkap : ContDiffOn ℝ ∞ L.kap D.cdom)
    (hcp : ∀ j, ContDiffOn ℝ ∞ (L.cp j) D.cdom) (hCm : ∀ j l, ContDiffOn ℝ ∞ (L.Cm j l) D.cdom)
    (he : ∀ j, ContDiffOn ℝ ∞ (L.e1t j) D.cdom)
    (hV : ∀ j, ContDiffOn ℝ ∞ (Cascade.lvV Y j) D.slab) (hVp : ∀ j, SPeriodic (Cascade.lvV Y j))
    (hVm : ∀ j, ∀ x ∈ D.slab, smean (Cascade.lvV Y j) x = 0)
    (hW : ∀ j, ContDiffOn ℝ ∞ (Cascade.lvW Y j) D.slab) (hWp : ∀ j, SPeriodic (Cascade.lvW Y j))
    {z : P3} (hz : z ∈ D.slab) :
    smean (Cascade.Somega L Y 2) z
      = casc_iii_o2_row L.N L.p L.cp (Cascade.Psi L (Cascade.lvW Y 0)) z := by
  have hU := D.isOpen_slab
  have hUs := D.sCyl_slab
  have hΨ : ContDiffOn ℝ ∞ (Cascade.Psi L (Cascade.lvW Y 0)) D.slab :=
    lem_5_6_C_asm_Psi_smooth L hk (hW 0)
  have hG : ContDiffOn ℝ ∞ (fun y ↦ dd Ltr.s.vec (Cascade.Psi L (Cascade.lvW Y 0)) y
      * (L.N * D1 L.cp (Cascade.Psi L (Cascade.lvW Y 0)) y)) D.slab :=
    (contDiffOn_dd hU hΨ _).mul (contDiffOn_const.mul (GradedSumCalculus.contDiffOn_D1 hcp hΨ))
  have hflux : Cascade.fluxOmega1 L Y 2 = smean (fun y ↦
      dd Ltr.s.vec (Cascade.Psi L (Cascade.lvW Y 0)) y
        * (L.N * D1 L.cp (Cascade.Psi L (Cascade.lvW Y 0)) y)) :=
    funext (lem_5_6_C_asm_fluxOmega1_two_eq L Y)
  rw [lem_5_6_C_asm_smean_Somega L hk hkap hcp hCm he hV hVp hVm hW hWp 2 hz,
    lem_5_6_C_asm_fluxOmega2_two_eq, lem_5_6_C_asm_fluxOmega2_two_eq, dd_const, dd_const,
    add_zero, add_zero, hflux]
  unfold casc_iii_o2_row dperp
  rw [dd_smean hU hUs hG _ hz]
  rfl

/-- The amplitude constant `2^(2kk+5) APsi² Acp` of the level two mean. -/
def casc_iii_o2_M2 (APsi Acp : ℝ) (kk : ℕ) : ℝ := 2 ^ (2 * kk + 5) * APsi ^ 2 * Acp

/-- The constant `casc_iii_o2_M2` is nonnegative. -/
private theorem casc_iii_o2_M2_nonneg (APsi Acp : ℝ) (hAcp : 0 ≤ Acp) (kk : ℕ) :
    0 ≤ casc_iii_o2_M2 APsi Acp kk := by cas

/-- The cascade lemma hypotheses give `N` and `σ` of the layer scales and the level setting of layer
`m` with `J k m` levels. -/
private theorem casc_iii_o2_hyp {W : LemmaSWindows} {Lc : Cascade.CascadeLetters} {P : DesignParams}
    {B : ProfileBounds} {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ}
    {Cb Cprime cj CRc : ℕ → ℝ} {K : ℝ} {Θb Ψb : ℝ → BoussinesqBlowup.R2 → ℝ}
    {LC : Cascade.LevelTableCoeffs} {rfrak : ℕ → ℝ} {L : Cascade.LayerCoeffs}
    {Minv : ℝ → AffineCore.Mat2} {ah bh : ℝ → ℝ} {Sc : CascadeClasses.Scales}
    {Y : ℕ → Cascade.LevelPair}
    (h : Cascade.CascadeLemmaHyp W Lc P B ε N1 k S m Cb Cprime cj CRc K Θb Ψb LC rfrak L Minv
      ah bh Sc Y) :
    L.N = Sc.N ∧ L.sigma = Sc.sigma ∧
      Cascade.LevelSetting Sc.toFrame L (S.M m) Minv (S.zeta m) (S.Gbelow P N1 k m)
        (S.ramp P N1 k m) (S.Theta m) (S.OmegaHat P N1 m)
        (fun t ↦ S.ramp P N1 k m t * S.Theta m t)
        (fun t ↦ S.ramp P N1 k m t * S.OmegaHat P N1 m t) P.F P.fBump ah bh (J k m) Y := by
  obtain ⟨-, -, hSc, hpins, -, hset⟩ := h
  exact ⟨hpins.1.trans hSc.2.1.symm, hpins.2.1.trans hSc.2.2.1.symm, hset⟩

/-- Under the cascade lemma hypotheses, with class bounds `APsi` on the stream function of level
zero and `Acp` on `cp`, the level two mean agrees on the slab with an `s` independent function in
`YMem` with amplitude `casc_iii_o2_M2 APsi Acp kk · Ystar² piL ℓ⁻² σ⁻²`. -/
private theorem casc_iii_o2_of {W : LemmaSWindows} {Lc : Cascade.CascadeLetters} {P : DesignParams}
    {B : ProfileBounds} {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ}
    {Cb Cprime cj CRc : ℕ → ℝ} {K : ℝ} {Θb Ψb : ℝ → BoussinesqBlowup.R2 → ℝ}
    {LC : Cascade.LevelTableCoeffs} {rfrak : ℕ → ℝ} {L : Cascade.LayerCoeffs}
    {Minv : ℝ → AffineCore.Mat2} {ah bh : ℝ → ℝ} {Sc : CascadeClasses.Scales}
    {Y : ℕ → Cascade.LevelPair}
    (hhyp : Cascade.CascadeLemmaHyp W Lc P B ε N1 k S m Cb Cprime cj CRc K Θb Ψb LC rfrak L Minv
      ah bh Sc Y)
    (hVm : ∀ n : ℕ, 1 ≤ n → n ≤ J k m → ∀ z ∈ Sc.toFrame.slab,
      CascadeClasses.smean (Cascade.lvV Y n) z = 0)
    {kk : ℕ} {APsi Acp : ℝ} (hAPsi : 0 ≤ APsi) (hAcp : 0 ≤ Acp)
    (hΨ : YMem Sc.toFrame (fun _ ↦ 1) (APsi * (Sc.Ystar * (Sc.N * Sc.sigma)⁻¹)) (kk + 3)
      (Cascade.Psi L (Cascade.lvW (Cascade.truncLv Y (J k m + 1)) 0)))
    (hcp : ∀ j : Fin 2, TMem Sc.toFrame (fun _ ↦ 1) (Acp * Sc.toFrame.piL) (kk + 3)
      (L.cp j)) :
    ∃ Φ : CascadeClasses.P3 → ℝ, CascadeClasses.YMem Sc.toFrame (fun _ ↦ 1)
        (casc_iii_o2_M2 APsi Acp kk
          * (Sc.Ystar ^ 2 * Sc.toFrame.piL * Sc.toFrame.ell⁻¹ ^ 2 * Sc.sigma⁻¹ ^ 2)) kk Φ ∧
      CascadeClasses.SIndep Φ ∧
      EqOn (fun z ↦ CascadeClasses.smean
        (Cascade.Somega L (Cascade.truncLv Y (J k m + 1)) 2) z) Φ Sc.toFrame.slab := by
  obtain ⟨hN, _, hS⟩ := casc_iii_o2_hyp hhyp
  obtain ⟨hV, hVp, hW, hWp, -, -⟩ := lem_5_6_C_asm_setting hS
  obtain ⟨hkap, hkinv, hcoef, -⟩ := lem_5_6_C_asm_data hS
  have hp1 : ‖L.p‖ = 1 := hS.1.2.2.1
  have hp : ∀ i, |L.p i| ≤ 1 := fun i ↦ (BoussinesqBlowup.abs_apply_le_norm L.p i).trans hp1.le
  have hVm' := lem_5_6_C_asm_lvV_mean_zero hS hVm
  have hA : 0 ≤ APsi * (Sc.Ystar * (Sc.N * Sc.sigma)⁻¹) := by
    have := Sc.N_pos; have := Sc.sigma_pos
    have hN' : 0 < Sc.N := Sc.N_pos
    have hσ' : 0 < Sc.sigma := Sc.sigma_pos
    have hY' : 0 < Sc.Ystar := Sc.Ystar_pos
    positivity
  have hAcp' : 0 ≤ Acp * Sc.toFrame.piL := mul_nonneg hAcp Sc.toFrame.piL_pos.le
  have hmem := casc_iii_o2_row_mem hp L.N hA hAcp' hΨ hcp
  refine ⟨casc_iii_o2_row L.N L.p L.cp (Cascade.Psi L (Cascade.lvW (Cascade.truncLv Y
      (J k m + 1)) 0)), ?_, casc_iii_o2_row_sIndep _ _ _ _, fun z hz ↦ ?_⟩
  · refine (hmem.mono (fun _ _ ↦ zero_le_one) (le_of_eq ?_) le_rfl)
    have hN' : Sc.N ≠ 0 := (Sc.N_pos).ne'
    have hσ' : Sc.sigma ≠ 0 := (Sc.sigma_pos).ne'
    rw [hN]
    unfold casc_iii_o2_M2
    field_simp
  · exact casc_iii_o2_row_eq (D := Sc.toFrame) L hkinv hkap (fun j ↦ (hcoef j).1)
      (fun j l ↦ (hcoef j).2.2.2 l) (fun j ↦ (hcoef j).2.2.1) hV hVp hVm' hW hWp hz

/-- The level two amplitude constant with `APsi` and `Acp` taken from the letters. -/
def casc_iii_o2_M2of (W : LemmaSWindows) (B : ProfileBounds) (Cb Cprime : ℕ → ℝ) (kk : ℕ) : ℝ :=
  casc_iii_o2_M2 (casc_iii_o2in_aux.casc_iii_o2in_APsi W B Cb Cprime kk)
    (casc_iii_o2in_aux.casc_iii_o2in_Acp Cb kk) kk

/-- The constant `casc_iii_o2_M2of` is nonnegative. -/
theorem casc_iii_o2_M2of_nonneg (W : LemmaSWindows) (B : ProfileBounds) (Cb Cprime : ℕ → ℝ)
    (kk : ℕ) : 0 ≤ casc_iii_o2_M2of W B Cb Cprime kk :=
  casc_iii_o2_M2_nonneg _ _ (casc_iii_o2in_aux.casc_iii_o2in_Acp_nonneg Cb kk) kk

/-- Under the cascade lemma hypotheses and Lemma 5.2 (f), at every order `kk ≤ k_m` the level two
mean of the vorticity source agrees on the slab with an `s` independent function in `YMem` with
amplitude `casc_iii_o2_M2of · Ystar² piL ℓ⁻² σ⁻²`. -/
theorem casc_iii_o2_main (h52f : Cascade.ClassAlgebraStatement) :
    ∀ (W : LemmaSWindows) (Lc : Cascade.CascadeLetters) (P : DesignParams) (B : ProfileBounds)
      (ε N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ) (Cb Cprime cj CRc : ℕ → ℝ) (K : ℝ)
      (Θb Ψb : ℝ → BoussinesqBlowup.R2 → ℝ) (LC : Cascade.LevelTableCoeffs) (rfrak : ℕ → ℝ)
      (L : Cascade.LayerCoeffs) (Minv : ℝ → AffineCore.Mat2) (ah bh : ℝ → ℝ)
      (Sc : CascadeClasses.Scales) (Y : ℕ → Cascade.LevelPair), W.Valid →
      Cascade.CascadeLemmaHyp W Lc P B ε N1 k S m Cb Cprime cj CRc K Θb Ψb LC rfrak L Minv ah bh
        Sc Y →
        ∀ kk : ℕ, kk ≤ k m →
          ∃ Φ : CascadeClasses.P3 → ℝ, CascadeClasses.YMem Sc.toFrame (fun _ ↦ 1)
            (casc_iii_o2_M2of W B Cb Cprime kk
              * (Sc.Ystar ^ 2 * Sc.toFrame.piL * Sc.toFrame.ell⁻¹ ^ 2 * Sc.sigma⁻¹ ^ 2)) kk Φ ∧
          CascadeClasses.SIndep Φ ∧
          EqOn (fun z ↦ CascadeClasses.smean
            (Cascade.Somega L (Cascade.truncLv Y (J k m + 1)) 2) z) Φ Sc.toFrame.slab := by
  intro W Lc P B ε N1 k S m Cb Cprime cj CRc K Θb Ψb LC rfrak L Minv ah bh Sc Y hW hhyp kk hkk
  obtain ⟨hAPsi, hΨ, hcp, hVm⟩ := casc_iii_o2in_aux.casc_iii_o2in_inputs h52f hW hhyp kk hkk
  exact casc_iii_o2_of hhyp hVm hAPsi (casc_iii_o2in_aux.casc_iii_o2in_Acp_nonneg Cb kk) hΨ hcp

end AffineCore.Construction.Cascade.CascIIIOmega2Aux
