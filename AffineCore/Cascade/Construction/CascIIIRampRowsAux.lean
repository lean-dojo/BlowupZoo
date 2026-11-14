/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Cascade.Construction.Prop57iSupportAux

public import AffineCore.Cascade.Statement.Main
import AffineCore.Cascade.Construction.CascIIIRampAux
import AffineCore.Cascade.Construction.Lem55CoreAux
import AffineCore.Cascade.Construction.LevelZeroClass
import AffineCore.Cascade.Construction.LevelZeroInputsAux
import AffineCore.Cascade.Construction.CascadeIForcesStageAux
import AffineCore.Cascade.Construction.HypFacets
import AffineCore.Cascade.Construction.LevelSettingFacets
import AffineCore.Cascade.Construction.LayerHypsOfAux
import AffineCore.Cascade.Proofs.PropagatorBound

/-!
# Class bounds of the ramp rows

`ramp_rows_mem` puts the ramp sources `SthetaRamp` and `SomegaRamp` of a layer in the class `YMem`
with weight 1 at every order `kk ≤ k_m`, with amplitudes `rampThetaConst · N^(-k_m-6) piL` and
`rampOmegaConst · N^(-k_m-5) piL`. During the ramp the amplitude vector is still at its seed size
`N^(-k_m-6)` (`cr_Ytop_ramp`), the ramp derivative and the amplitude vector have gauge controlled
derivatives, and by Lemma 5.5 the ramp sources factor as `w'(t) Y(t) F(s) f(a / ℓ)` (`cr_factors`).
-/

public section

noncomputable section
open Real Set
open scoped ContDiff Topology

namespace AffineCore.Construction.Cascade.CascIIIRampRowsAux

open AffineCore AffineCore.Cascade BoussinesqBlowup PDE
open AffineCore.CascadeClasses (TMem YMem YBnd SPeriodic iter)

/-- The constant `(2 + |ε|) e^(1 + ε)` of the amplitude vector during the ramp. -/
def rampY0Const (ε : ℝ) : ℝ := (2 + |ε|) * Real.exp (1 + ε)

/-- `rampY0Const` is nonnegative. -/
private theorem rampY0Const_nonneg (ε : ℝ) : 0 ≤ rampY0Const ε :=
  mul_nonneg (by positivity) (Real.exp_pos _).le

/-- The class amplitude constant of the temperature ramp row at order `kk`. -/
def rampThetaConst (ε : ℝ) (B : ProfileBounds) (Cprime : ℕ → ℝ) (kk : ℕ) : ℝ :=
  2 ^ kk * (2 ^ kk * Cbar B.etaN (kk + 1) * Cbar Cprime kk * rampY0Const ε)
    * Cbar B.FN kk * Cbar B.fN kk

/-- The class amplitude constant of the vorticity ramp row at order `kk`. -/
def rampOmegaConst (ε : ℝ) (B : ProfileBounds) (Cprime : ℕ → ℝ) (kk : ℕ) : ℝ :=
  2 ^ kk * (2 ^ kk * Cbar B.etaN (kk + 1) * Cbar Cprime kk * rampY0Const ε)
    * Cbar B.FN (kk + 1) * Cbar B.fN kk

/-- `rampThetaConst` is nonnegative. -/
theorem rampThetaConst_nonneg (ε : ℝ) (B : ProfileBounds) (Cprime : ℕ → ℝ) (kk : ℕ) :
    0 ≤ rampThetaConst ε B Cprime kk := by
  unfold rampThetaConst
  have := rampY0Const_nonneg ε
  have := Cbar_nonneg B.etaN (kk + 1); have := Cbar_nonneg Cprime kk
  have := Cbar_nonneg B.FN kk; have := Cbar_nonneg B.fN kk
  positivity

/-- `rampOmegaConst` is nonnegative. -/
theorem rampOmegaConst_nonneg (ε : ℝ) (B : ProfileBounds) (Cprime : ℕ → ℝ) (kk : ℕ) :
    0 ≤ rampOmegaConst ε B Cprime kk := by
  unfold rampOmegaConst
  have := rampY0Const_nonneg ε
  have := Cbar_nonneg B.etaN (kk + 1); have := Cbar_nonneg Cprime kk
  have := Cbar_nonneg B.FN (kk + 1); have := Cbar_nonneg B.fN kk
  positivity

/-- On the ramp window the amplitude vector is at most `rampY0Const ε · N_m^(-k_m - 6)`, by `H3`. -/
private theorem cr_Ytop_ramp {W : LemmaSWindows} {Lc : CascadeLetters} {P : DesignParams}
    {B : ProfileBounds}
    {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ} {Cb Cprime cj CRc : ℕ → ℝ} {K : ℝ}
    {Kmaster : ℕ → ℝ} (hbase : CascadeHypBase W Lc P B ε N1 k S m Cb Cprime cj CRc K Kmaster)
    {t : ℝ} (ht : t ∈ rampWin P N1 k S m) :
    ‖S.Ytop P N1 m t‖ ≤ rampY0Const ε * N P N1 m ^ (-((k m : ℕ) : ℝ) - 6) := by
  obtain ⟨hΘ, hΩ⟩ := hbase.h3.ramp t ht
  have hN : 0 < N P N1 m := zero_lt_one.trans hbase.h0p.reading1.1
  have hσ : 0 < S.sigma (m - 1) := zero_lt_one.trans_le hbase.h0p.sigma_window.1
  have hseed : |thetaSeed P N1 k m| = N P N1 m ^ (-((k m : ℕ) : ℝ) - 6) := by
    unfold thetaSeed seedSlack
    rw [abs_neg, abs_of_pos (Real.rpow_pos_of_pos hN _)]; congr 1; ring
  have hΩh : |S.OmegaHat P N1 m t| ≤ (1 + ε) * |S.Theta m t| := by
    unfold SkeletonReadout.OmegaHat
    rw [abs_div, abs_mul, abs_of_pos hσ, abs_of_pos hN]
    rw [div_le_iff₀ hN]
    calc S.sigma (m - 1) * |S.Omega m t|
        ≤ S.sigma (m - 1) * ((1 + ε) * (N P N1 m / S.sigma (m - 1)) * |S.Theta m t|) :=
          mul_le_mul_of_nonneg_left hΩ hσ.le
      _ = (1 + ε) * |S.Theta m t| * N P N1 m := by field_simp
  have h0 : (S.Ytop P N1 m t) 0 = S.Theta m t :=
    Cascade.PropagatorBoundStatement.p51c_Ytop_apply0 S P N1 m t
  have h1 : (S.Ytop P N1 m t) 1 = S.OmegaHat P N1 m t :=
    Cascade.PropagatorBoundStatement.p51c_Ytop_apply1 S P N1 m t
  have hΘ0 := abs_nonneg (S.Theta m t)
  have hε : 1 + ε ≤ 1 + |ε| := by linarith [le_abs_self ε]
  calc ‖S.Ytop P N1 m t‖ ≤ |(S.Ytop P N1 m t) 0| +
        |(S.Ytop P N1 m t) 1| := _root_.BoussinesqBlowup.norm_le_abs_add_abs _
    _ = |S.Theta m t| + |S.OmegaHat P N1 m t| := by rw [h0, h1]
    _ ≤ |S.Theta m t| + (1 + |ε|) * |S.Theta m t| := by nlinarith
    _ = (2 + |ε|) * |S.Theta m t| := by ring
    _ ≤ (2 + |ε|) * (Real.exp (1 + ε) * |thetaSeed P N1 k m|) :=
        mul_le_mul_of_nonneg_left hΘ (by positivity)
    _ = rampY0Const ε * N P N1 m ^ (-((k m : ℕ) : ℝ) - 6) := by
        rw [hseed]; unfold rampY0Const; ring

/-- The derivatives within the window of the ramp derivative are at most `Cbar etaN · Π · Π^b`. -/
private theorem cr_dramp_bound {W : LemmaSWindows} {Lc : CascadeLetters} {P : DesignParams}
    {B : ProfileBounds}
    {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ} {Cb Cprime cj CRc : ℕ → ℝ} {K : ℝ}
    {Kmaster : ℕ → ℝ} (hbase : CascadeHypBase W Lc P B ε N1 k S m Cb Cprime cj CRc K Kmaster)
    {kk : ℕ} (hkk : kk + 1 ≤ rStar k m) :
    ∀ b, b ≤ kk → ∀ t ∈ S.Iwin m,
      |iteratedDerivWithin b (deriv (S.ramp P N1 k m)) (S.Iwin m) t|
        ≤ Cbar B.etaN (kk + 1) * gaugePi P N1 m * gaugePi P N1 m ^ b := by
  intro b hb t ht
  have hramp := hbase.h2.ramp
  have hS : ContDiff ℝ ∞ (S.ramp P N1 k m) := (LayerHypsOfAux.H8_ramp hbase.h8).1
  have hU : UniqueDiffOn ℝ (S.Iwin m) := uniqueDiffOn_Ico _ _
  have hdiff : ∀ τ ∈ S.Iwin m,
      derivWithin (S.ramp P N1 k m) (S.Iwin m) τ = deriv (S.ramp P N1 k m) τ :=
    fun τ hτ ↦ ((hS.differentiable (by simp)).differentiableAt).derivWithin (hU τ hτ)
  have h1 : iteratedDerivWithin b (deriv (S.ramp P N1 k m)) (S.Iwin m) t
      = iteratedDerivWithin (b + 1) (S.ramp P N1 k m) (S.Iwin m) t := by
    rw [iteratedDerivWithin_succ']
    exact (iteratedDerivWithin_congr (fun τ hτ ↦ (hdiff τ hτ).symm) ht)
  rw [h1]
  have h2 := hramp.2 (b + 1) (by omega) t ht
  rw [Real.norm_eq_abs, mul_one] at h2
  have hPg : 0 ≤ gaugePi P N1 m := (inv_pos.2 hbase.ell_pos).le.trans hbase.h0p.ellInv_le
  calc |iteratedDerivWithin (b + 1) (S.ramp P N1 k m) (S.Iwin m) t|
      ≤ B.etaN (b + 1) * gaugePi P N1 m ^ (b + 1) := h2
    _ ≤ Cbar B.etaN (kk + 1) * gaugePi P N1 m ^ (b + 1) :=
        mul_le_mul_of_nonneg_right (le_Cbar B.etaN (by omega)) (pow_nonneg hPg _)
    _ = Cbar B.etaN (kk + 1) * gaugePi P N1 m * gaugePi P N1 m ^ b := by ring

/-- The derivatives of a component of the amplitude vector are at most `Cbar Cprime · Π^b |Ytop|`,
by `H4`. -/
private theorem cr_comp_bound {W : LemmaSWindows} {Lc : CascadeLetters} {P : DesignParams}
    {B : ProfileBounds}
    {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ} {Cb Cprime cj CRc : ℕ → ℝ} {K : ℝ}
    {Kmaster : ℕ → ℝ} (hbase : CascadeHypBase W Lc P B ε N1 k S m Cb Cprime cj CRc K Kmaster)
    (i : Fin 2) {kk : ℕ} (hkk : kk ≤ rStar k m) :
    ∀ b, b ≤ kk → ∀ t ∈ S.Iwin m,
      |iteratedDerivWithin b (fun τ ↦ (S.Ytop P N1 m τ) i) (S.Iwin m) t|
        ≤ Cbar Cprime kk * gaugePi P N1 m ^ b * 1 * ‖S.Ytop P N1 m t‖ := by
  intro b hb t ht
  obtain ⟨hYs, hYb⟩ := hbase.h4.deriv
  have hU : UniqueDiffOn ℝ (S.Iwin m) := uniqueDiffOn_Ico _ _
  rw [LevelZeroInputsAux.iteratedDerivWithin_apply_lz hU hYs i b ht, mul_one]
  have hPg : 0 ≤ gaugePi P N1 m := (inv_pos.2 hbase.ell_pos).le.trans hbase.h0p.ellInv_le
  calc |(iteratedDerivWithin b (S.Ytop P N1 m) (S.Iwin m) t) i|
      ≤ ‖iteratedDerivWithin b (S.Ytop P N1 m) (S.Iwin m) t‖ :=
        BoussinesqBlowup.abs_apply_le_norm _ _
    _ ≤ Cprime b * gaugePi P N1 m ^ b * ‖S.Ytop P N1 m t‖ := hYb b (hb.trans hkk) t ht
    _ ≤ Cbar Cprime kk * gaugePi P N1 m ^ b * ‖S.Ytop P N1 m t‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_Cbar Cprime hb)
          (pow_nonneg hPg _)) (norm_nonneg _)

/-- The derivatives of `w' · Ytop_i` are at most `2^b Cbar etaN Π Cbar Cprime Π^b |Ytop|`. -/
private theorem cr_prod_bound {W : LemmaSWindows} {Lc : CascadeLetters} {P : DesignParams}
    {B : ProfileBounds}
    {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ} {Cb Cprime cj CRc : ℕ → ℝ} {K : ℝ}
    {Kmaster : ℕ → ℝ} (hbase : CascadeHypBase W Lc P B ε N1 k S m Cb Cprime cj CRc K Kmaster)
    (i : Fin 2) {kk : ℕ} (hkk : kk + 1 ≤ rStar k m) :
    ∀ b, b ≤ kk → ∀ t ∈ S.Iwin m,
      |iteratedDerivWithin b (fun τ ↦ deriv (S.ramp P N1 k m) τ * (S.Ytop P N1 m τ) i)
          (S.Iwin m) t|
        ≤ 2 ^ b * (Cbar B.etaN (kk + 1) * gaugePi P N1 m) * Cbar Cprime kk
          * gaugePi P N1 m ^ b * 1 * ‖S.Ytop P N1 m t‖ := by
  have hS : ContDiff ℝ ∞ (S.ramp P N1 k m) := (LayerHypsOfAux.H8_ramp hbase.h8).1
  have hdS : ContDiff ℝ ∞ (deriv (S.ramp P N1 k m)) := hS.iterate_deriv 1
  have hYs := hbase.h4.deriv.1
  have hYi : ContDiffOn ℝ ∞ (fun τ ↦ (S.Ytop P N1 m τ) i) (S.Iwin m) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i : R2 →L[ℝ] ℝ).contDiff.comp_contDiffOn hYs)
  exact LevelZeroClass.amp_step (uniqueDiffOn_Ico _ _) hdS.contDiffOn hYi
    (cr_dramp_bound hbase hkk) (cr_comp_bound hbase i (by omega))

/-- After the ramp window the ramp derivative vanishes near every time. -/
private theorem cr_dramp_eventually_zero {W : LemmaSWindows} {Lc : CascadeLetters}
    {P : DesignParams} {B : ProfileBounds} {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ}
    {Cb Cprime cj CRc : ℕ → ℝ} {K : ℝ} {Kmaster : ℕ → ℝ}
    (hbase : CascadeHypBase W Lc P B ε N1 k S m Cb Cprime cj CRc K Kmaster) {t : ℝ}
    (ht : S.tIn m + (S.Gam P N1 k m)⁻¹ < t) :
    (fun τ ↦ deriv (S.ramp P N1 k m) τ) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h1, -, -, -, -⟩ := hbase.h8
  have hU : IsOpen (Ioi (S.tIn m + (S.Gam P N1 k m)⁻¹)) := isOpen_Ioi
  filter_upwards [hU.mem_nhds ht] with τ hτ
  have hloc : (S.ramp P N1 k m) =ᶠ[𝓝 τ] fun _ ↦ (1 : ℝ) :=
    Filter.eventually_of_mem (hU.mem_nhds hτ) (fun σ hσ ↦ h1 σ (le_of_lt hσ))
  rw [hloc.deriv_eq]; simp

/-- The time factor of the temperature ramp source, `(w Θ)' - ah w Ωh`. -/
def cTheta (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ) (ah : ℝ → ℝ) :
    ℝ → ℝ :=
  fun t ↦ deriv (fun τ ↦ S.ramp P N1 k m τ * S.Theta m τ) t
    - ah t * (S.ramp P N1 k m t * S.OmegaHat P N1 m t)

/-- The time factor of the vorticity ramp source, `(w Ωh)' - bh w Θ`. -/
def cOmega (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ) (bh : ℝ → ℝ) :
    ℝ → ℝ :=
  fun t ↦ deriv (fun τ ↦ S.ramp P N1 k m τ * S.OmegaHat P N1 m τ) t
    - bh t * (S.ramp P N1 k m t * S.Theta m t)

/-- In the level setting of layer `m`, the factors `cTheta` and `cOmega` are smooth, vanish before
planting and equal `w' Ytop_0` and `w' Ytop_1` on the window. -/
private theorem cr_factors {W : LemmaSWindows} {Lc : CascadeLetters} {P : DesignParams}
    {B : ProfileBounds}
    {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ} {Cb Cprime cj CRc : ℕ → ℝ} {K : ℝ}
    {Kmaster : ℕ → ℝ} {L : LayerCoeffs} {Minv : ℝ → Mat2} {ah bh : ℝ → ℝ}
    {Sc : CascadeClasses.Scales} {Y : ℕ → LevelPair}
    (hbase : CascadeHypBase W Lc P B ε N1 k S m Cb Cprime cj CRc K Kmaster)
    (hSc : IsLayerScales P N1 S m Sc)
    (hset : LevelSetting Sc.toFrame L (S.M m) Minv (S.zeta m) (S.Gbelow P N1 k m) (S.ramp P N1 k m)
      (S.Theta m) (S.OmegaHat P N1 m) (fun t ↦ S.ramp P N1 k m t * S.Theta m t)
      (fun t ↦ S.ramp P N1 k m t * S.OmegaHat P N1 m t) P.F P.fBump ah bh (J k m) Y) :
    (ContDiffOn ℝ ∞ (cTheta P N1 k S m ah) Sc.toFrame.cdom ∧
      (∀ t, t ≤ Sc.toFrame.tin → cTheta P N1 k S m ah t = 0) ∧
      ∀ t ∈ S.Iwin m, cTheta P N1 k S m ah t = deriv (S.ramp P N1 k m) t * (S.Ytop P N1 m t) 0) ∧
    (ContDiffOn ℝ ∞ (cOmega P N1 k S m bh) Sc.toFrame.cdom ∧
      (∀ t, t ≤ Sc.toFrame.tin → cOmega P N1 k S m bh t = 0) ∧
      ∀ t ∈ S.Iwin m,
        cOmega P N1 k S m bh t = deriv (S.ramp P N1 k m) t * (S.Ytop P N1 m t) 1) := by
  obtain ⟨⟨ht0, htin, hT, -, -, -⟩, -, -, -, -⟩ := hSc
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hS, h0, -, hflat, hPΘ, hPΩ, -⟩ := hbase.h8
  have hdata := hset.data
  have hcdom : Sc.toFrame.cdom = Ioo 0 S.Tstar := by
    change Ioo Sc.toFrame.t0 Sc.toFrame.Tstar = Ioo 0 S.Tstar; rw [ht0, hT]
  have hI : Sc.toFrame.I = S.Iwin m := by
    change Ico Sc.toFrame.tin Sc.toFrame.Tstar = Ico (S.tIn m) S.Tstar; rw [htin, hT]
  have htimes := hbase.h0p.times
  have hIcdom : S.Iwin m ⊆ Ioo 0 S.Tstar := fun t ht ↦ ⟨htimes.1.trans_le ht.1, ht.2⟩
  have hdPΘ := ((contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioo).1 hPΘ).2
  have hdPΩ := ((contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioo).1 hPΩ).2
  have hah : ContDiffOn ℝ ∞ ah (Ioo 0 S.Tstar) := hcdom ▸ hdata.ah_smooth
  have hbh : ContDiffOn ℝ ∞ bh (Ioo 0 S.Tstar) := hcdom ▸ hdata.bh_smooth
  have hwd : ∀ t, DifferentiableAt ℝ (S.ramp P N1 k m) t :=
    fun t ↦ (hS.differentiable (by simp)).differentiableAt
  have hdw0 : deriv (S.ramp P N1 k m) (S.tIn m) = 0 := by
    have := hflat 1 le_rfl; rwa [iteratedDeriv_one] at this
  have hon : ∀ t ∈ S.Iwin m,
      deriv (fun τ ↦ S.ramp P N1 k m τ * S.Theta m τ) t
        = deriv (S.ramp P N1 k m) t * S.Theta m t
          + S.ramp P N1 k m t * (ah t * S.OmegaHat P N1 m t) ∧
      deriv (fun τ ↦ S.ramp P N1 k m τ * S.OmegaHat P N1 m τ) t
        = deriv (S.ramp P N1 k m) t * S.OmegaHat P N1 m t
          + S.ramp P N1 k m t * (bh t * S.Theta m t) := by
    intro t ht
    have ht' : t ∈ Sc.toFrame.I := hI.symm ▸ ht
    have hto : t ∈ Ioo 0 S.Tstar := hIcdom ht
    refine ⟨LevelExpansionCore.deriv_ramped ht'
        ((hPΘ.contDiffAt (isOpen_Ioo.mem_nhds hto)).differentiableAt (by simp))
        (fun _ _ ↦ rfl) (hwd t) (hdata.theta_deriv ht'),
      LevelExpansionCore.deriv_ramped ht'
        ((hPΩ.contDiffAt (isOpen_Ioo.mem_nhds hto)).differentiableAt
        (by simp)) (fun _ _ ↦ rfl) (hwd t) (hdata.omega_deriv ht')⟩
  have hbefore : ∀ t, t < S.tIn m →
      deriv (fun τ ↦ S.ramp P N1 k m τ * S.Theta m τ) t = 0 ∧
      deriv (fun τ ↦ S.ramp P N1 k m τ * S.OmegaHat P N1 m τ) t = 0 := by
    intro t ht
    have hU : IsOpen (Iio (S.tIn m)) := isOpen_Iio
    have h1 : (fun τ ↦ S.ramp P N1 k m τ * S.Theta m τ) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (hU.mem_nhds ht) (fun σ hσ ↦ by grind)
    have h2 : (fun τ ↦ S.ramp P N1 k m τ * S.OmegaHat P N1 m τ) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (hU.mem_nhds ht) (fun σ hσ ↦ by grind)
    rw [h1.deriv_eq, h2.deriv_eq]; simp
  have htinI : S.tIn m ∈ S.Iwin m := ⟨le_rfl, htimes.2.1⟩
  refine ⟨⟨?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩, ⟨?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩⟩
  · rw [hcdom]; exact hdPΘ.sub (hah.mul hPΩ)
  · rw [htin] at ht
    change deriv (fun τ ↦ S.ramp P N1 k m τ * S.Theta m τ) t
      - ah t * (S.ramp P N1 k m t * S.OmegaHat P N1 m t) = 0
    rcases lt_or_eq_of_le ht with hlt | rfl
    · rw [(hbefore t hlt).1, h0 t ht]; ring
    · rw [(hon _ htinI).1, hdw0, h0 _ le_rfl]; ring
  · change deriv (fun τ ↦ S.ramp P N1 k m τ * S.Theta m τ) t
      - ah t * (S.ramp P N1 k m t * S.OmegaHat P N1 m t) = _
    rw [(hon t ht).1, Cascade.PropagatorBoundStatement.p51c_Ytop_apply0]; ring
  · rw [hcdom]; exact hdPΩ.sub (hbh.mul hPΘ)
  · rw [htin] at ht
    change deriv (fun τ ↦ S.ramp P N1 k m τ * S.OmegaHat P N1 m τ) t
      - bh t * (S.ramp P N1 k m t * S.Theta m t) = 0
    rcases lt_or_eq_of_le ht with hlt | rfl
    · rw [(hbefore t hlt).2, h0 t ht]; ring
    · rw [(hon _ htinI).2, hdw0, h0 _ le_rfl]; ring
  · change deriv (fun τ ↦ S.ramp P N1 k m τ * S.OmegaHat P N1 m τ) t
      - bh t * (S.ramp P N1 k m t * S.Theta m t) = _
    rw [(hon t ht).2, Cascade.PropagatorBoundStatement.p51c_Ytop_apply1]; ring

/-- A smooth `c` equal to `w' Ytop_i` on the window has derivatives at most
`2^kk Cbar etaN Cbar Cprime rampY0Const N^(-k_m-6) piL piL^j` and vanishes off the ramp window.
-/
private theorem cr_factor_bounds {W : LemmaSWindows} {Lc : CascadeLetters} {P : DesignParams}
    {B : ProfileBounds}
    {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ} {Cb Cprime cj CRc : ℕ → ℝ} {K : ℝ}
    {Kmaster : ℕ → ℝ} {Sc : CascadeClasses.Scales}
    (hbase : CascadeHypBase W Lc P B ε N1 k S m Cb Cprime cj CRc K Kmaster)
    (hSc : IsLayerScales P N1 S m Sc) (i : Fin 2) {c : ℝ → ℝ}
    (hcs : ContDiffOn ℝ ∞ c Sc.toFrame.cdom)
    (hcI : ∀ t ∈ S.Iwin m, c t = deriv (S.ramp P N1 k m) t * (S.Ytop P N1 m t) i)
    {kk : ℕ} (hkk : kk + 1 ≤ rStar k m) :
    (∀ j ≤ kk, ∀ t ∈ Sc.toFrame.I, |iteratedDeriv j c t|
        ≤ (2 ^ kk * Cbar B.etaN (kk + 1) * Cbar Cprime kk * rampY0Const ε
            * Sc.N ^ (-((k m : ℕ) : ℝ) - 6)) * Sc.piL * Sc.piL ^ j) ∧
    (∀ j ≤ kk, ∀ t ∈ Sc.toFrame.I, t ∉ rampWin P N1 k S m → iteratedDeriv j c t = 0) := by
  obtain ⟨⟨_, htin, hT, -, hpi, -⟩, hN, -, -, -⟩ := hSc
  have hI : Sc.toFrame.I = S.Iwin m := by
    change Ico Sc.tin Sc.Tstar = Ico (S.tIn m) S.Tstar; rw [htin, hT]
  have hpi' : Sc.piL = gaugePi P N1 m := hpi
  have hN' : Sc.N = N P N1 m := hN
  have hPg : 0 ≤ gaugePi P N1 m := (inv_pos.2 hbase.ell_pos).le.trans hbase.h0p.ellInv_le
  have hGam : 0 < S.Gam P N1 k m :=
    (inv_pos.2 ((inv_pos.2 hbase.ell_pos).trans_le hbase.h0p.ellInv_le)).trans_le
      hbase.h0p.gam_window.1
  have hwithin : ∀ j, ∀ t ∈ S.Iwin m, iteratedDeriv j c t
      = iteratedDerivWithin j (fun τ ↦ deriv (S.ramp P N1 k m) τ * (S.Ytop P N1 m τ) i)
          (S.Iwin m) t := by
    intro j t ht
    rw [← LevelZeroInputsAux.iteratedDerivWithin_I_eq_lz Sc.toFrame hcs j (hI.symm ▸ ht), hI]
    exact iteratedDerivWithin_congr (fun τ hτ ↦ hcI τ hτ) ht
  have hzero : ∀ j, ∀ t ∈ S.Iwin m, t ∉ rampWin P N1 k S m → iteratedDeriv j c t = 0 := by
    intro j t ht htR
    have hgt : S.tIn m + (S.Gam P N1 k m)⁻¹ < t := by
      by_contra h; exact htR ⟨ht.1, not_lt.1 h⟩
    have hU : IsOpen (Ioo (S.tIn m + (S.Gam P N1 k m)⁻¹) S.Tstar) := isOpen_Ioo
    have hsub : Ioo (S.tIn m + (S.Gam P N1 k m)⁻¹) S.Tstar ⊆ S.Iwin m := fun τ hτ ↦
      ⟨((le_add_of_nonneg_right (inv_nonneg.2 hGam.le)).trans hτ.1.le), hτ.2⟩
    have hdw := cr_dramp_eventually_zero hbase hgt
    have hev : c =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
      have h1 : ∀ᶠ τ in 𝓝 t, τ ∈ Ioo (S.tIn m + (S.Gam P N1 k m)⁻¹) S.Tstar :=
        hU.mem_nhds ⟨hgt, ht.2⟩
      filter_upwards [h1, hdw] with τ hτ hτ'
      rw [hcI τ (hsub hτ), hτ', zero_mul]
    rw [hev.iteratedDeriv_eq, iteratedDeriv_fun_const_zero]
  refine ⟨fun j hj t ht ↦ ?_, fun j _ t ht htR ↦ hzero j t (hI ▸ ht) htR⟩
  rw [hI] at ht
  have hR0 : 0 ≤ (2 ^ kk * Cbar B.etaN (kk + 1) * Cbar Cprime kk * rampY0Const ε
      * Sc.N ^ (-((k m : ℕ) : ℝ) - 6)) * Sc.piL * Sc.piL ^ j := by
    have := Cbar_nonneg B.etaN (kk + 1); have := Cbar_nonneg Cprime kk
    have := rampY0Const_nonneg ε
    have : 0 ≤ Sc.N ^ (-((k m : ℕ) : ℝ) - 6) :=
      Real.rpow_nonneg (zero_le_one.trans Sc.one_lt_N.le) _
    have : 0 ≤ Sc.piL := hpi' ▸ hPg
    positivity
  by_cases htR : t ∈ rampWin P N1 k S m
  · rw [hwithin j t ht]
    refine (cr_prod_bound hbase i hkk j hj t ht).trans ?_
    have hY := cr_Ytop_ramp hbase htR
    rw [← hN'] at hY
    rw [hpi', mul_one]
    have h2 : (2 : ℝ) ^ j ≤ 2 ^ kk := pow_le_pow_right₀ (by norm_num) hj
    have hη := Cbar_nonneg B.etaN (kk + 1); have hC := Cbar_nonneg Cprime kk
    calc 2 ^ j * (Cbar B.etaN (kk + 1) * gaugePi P N1 m) * Cbar Cprime kk * gaugePi P N1 m ^ j
          * ‖S.Ytop P N1 m t‖
        = 2 ^ j * ‖S.Ytop P N1 m t‖
          * (Cbar B.etaN (kk + 1) * Cbar Cprime kk * gaugePi P N1 m * gaugePi P N1 m ^ j) := by
          linarith
      _ ≤ 2 ^ kk * (rampY0Const ε * Sc.N ^ (-((k m : ℕ) : ℝ) - 6))
          * (Cbar B.etaN (kk + 1) * Cbar Cprime kk * gaugePi P N1 m * gaugePi P N1 m ^ j) :=
          mul_le_mul_of_nonneg_right (mul_le_mul h2 hY (norm_nonneg _) (by positivity))
            (by positivity)
      _ = _ := by ring
  · rw [hzero j t ht htR, abs_zero]; exact hR0

/-- The derivatives of a constant are at most `|c| Pg^j` for `Pg ≥ 1`. -/
private theorem cr_iteratedDeriv_const_le (c : ℝ) {Pg : ℝ} (hPg : 1 ≤ Pg) (j : ℕ) (t : ℝ) :
    |iteratedDeriv j (fun _ : ℝ ↦ c) t| ≤ |c| * Pg ^ j := by
  cases j with
  | zero => simp
  | succ n =>
    rw [iteratedDeriv_succ']
    have : deriv (fun _ : ℝ ↦ c) = fun _ ↦ 0 := by funext x; simp
    rw [this, iteratedDeriv_fun_const_zero, abs_zero]
    exact mul_nonneg (abs_nonneg c) (pow_nonneg (zero_le_one.trans hPg) _)

/-- The profile `F` and its derivative are smooth, `2π` periodic and have derivatives up to `kk`
bounded by the running maxima of `FN`. -/
private theorem cr_profileF {P : DesignParams} {B : ProfileBounds} (hadm : P.Admissible)
    (hB : B.Holds P) (kk : ℕ) :
    (ContDiff ℝ ∞ P.F ∧ Function.Periodic P.F (2 * π) ∧
      ∀ i ≤ kk, ∀ s : ℝ, |iteratedDeriv i P.F s| ≤ Cbar B.FN kk) ∧
    (ContDiff ℝ ∞ (deriv P.F) ∧ Function.Periodic (deriv P.F) (2 * π) ∧
      ∀ i ≤ kk, ∀ s : ℝ, |iteratedDeriv i (deriv P.F) s| ≤ Cbar B.FN (kk + 1)) := by
  have hF := hadm.F_smooth
  have hFb := hB.2.2.1
  have hper : Function.Periodic (deriv P.F) (2 * π) := by
    intro s
    have h := funext hadm.F_periodic
    rw [← deriv_comp_add_const, h]
  refine ⟨⟨hF, hadm.F_periodic, fun i hi s ↦ ?_⟩, ⟨hF.iterate_deriv 1, hper, fun i hi s ↦ ?_⟩⟩
  · have h := hFb i s; rw [Real.norm_eq_abs] at h
    exact h.trans (le_Cbar B.FN hi)
  · rw [← iteratedDeriv_succ']
    have h := hFb (i + 1) s; rw [Real.norm_eq_abs] at h
    exact h.trans (le_Cbar B.FN (by omega))

/-- The rescaled bump `f(a / ℓ)` is smooth, supported in the ball of radius `ℓ`, with partial
derivatives of order `|u| ≤ kk` at most `Cbar fN kk ℓ^(-|u|)`. -/
private theorem cr_profileG (D : CascadeClasses.Frame) {P : DesignParams} {B : ProfileBounds}
    (hadm : P.Admissible) (hB : B.Holds P) (hf0 : ∀ a : R2, 1 < ‖a‖ → P.fBump a = 0) (kk : ℕ) :
    ContDiff ℝ ∞ (fun a : R2 ↦ P.fBump (D.ell⁻¹ • a)) ∧
    (∀ a : R2, D.ell < ‖a‖ → P.fBump (D.ell⁻¹ • a) = 0) ∧
    (∀ u : List (Fin 2), u.length ≤ kk → ∀ a : R2, ‖a‖ ≤ D.ell →
      |iteratedPartialDeriv u (fun a : R2 ↦ P.fBump (D.ell⁻¹ • a)) a| ≤
        Cbar B.fN kk * D.ell⁻¹ ^ u.length) := by
  have hf := hadm.fBump_smooth
  have hfb := hB.2.2.2.1
  obtain ⟨h1, h2, h3⟩ := LevelZeroClass.rescaled_profile (D := D) (fb := B.fN) hf hf0
    (fun u a _ ↦ (LevelZeroClass.abs_iteratedPartialDeriv_le hf u a).trans (hfb u.length a))
  refine ⟨h1, h2, fun u hu a ha ↦ (h3 u a ha).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (le_Cbar B.fN hu) (pow_nonneg (inv_nonneg.2 D.ell_pos.le) _)

/-- In a level setting the two ramp sources are `Good`. -/
private theorem cr_rows_good {D : CascadeClasses.Frame} {L : LayerCoeffs} {M Minv : ℝ → Mat2}
    {ζ G : ℝ → R2} {w Θ Ωh PΘ PΩ F : ℝ → ℝ} {f : R2 → ℝ} {ah bh : ℝ → ℝ} {J : ℕ} {Y : ℕ → LevelPair}
    (hset : LevelSetting D L M Minv ζ G w Θ Ωh PΘ PΩ F f ah bh J Y) :
    GoodFunctions.Good D (SthetaRamp L Y) ∧ GoodFunctions.Good D (SomegaRamp L Y) := by
  have hL := GoodFunctions.coeffsOK_of_setting hset
  have hY := GoodFunctions.niceFamily_trunc hset
  rw [← GoodFunctions.SthetaRamp_truncLv L Y (Nat.succ_pos J),
    ← GoodFunctions.SomegaRamp_truncLv L Y (Nat.succ_pos J)]
  have hV := (hY 0).1
  have hΨ := GoodFunctions.Good.PsiLv hL hY 0
  have hc1 := hL.2.2.2.1
  have hc2 := hL.2.2.2.2
  have hkap := hL.1
  constructor
  · have h := (hV.dd CascadeClasses.Ltr.t.vec).add
      ((GoodFunctions.Good.tcoef_mul hc1 (hΨ.dd CascadeClasses.Ltr.s.vec)).const_mul L.N)
    have hfun : SthetaRamp L (truncLv Y (J + 1)) = fun x ↦
        CascadeClasses.dd CascadeClasses.Ltr.t.vec (lvV (truncLv Y (J + 1)) 0) x
        + L.N * (L.c1 x.1 * CascadeClasses.dd CascadeClasses.Ltr.s.vec
            (PsiLv L (truncLv Y (J + 1)) 0) x) := by
      funext x
      change CascadeClasses.dd CascadeClasses.Ltr.t.vec (lvV (truncLv Y (J + 1)) 0) x
        + L.N * L.c1 x.1 * CascadeClasses.dd CascadeClasses.Ltr.s.vec
            (PsiLv L (truncLv Y (J + 1)) 0) x = _
      rw [mul_assoc]
    rw [hfun]; exact h
  · have hin := GoodFunctions.Good.tcoef_mul hkap ((hΨ.dd CascadeClasses.Ltr.s.vec).dd
      CascadeClasses.Ltr.s.vec)
    have h := ((hin.const_mul (L.N ^ 2)).dd CascadeClasses.Ltr.t.vec).sub
      ((GoodFunctions.Good.tcoef_mul hc2 (hV.dd CascadeClasses.Ltr.s.vec)).const_mul L.N)
    have hfun : SomegaRamp L (truncLv Y (J + 1)) = fun x ↦
        CascadeClasses.dd CascadeClasses.Ltr.t.vec (fun y ↦ L.N ^ 2 * (L.kap y.1
          * CascadeClasses.dd CascadeClasses.Ltr.s.vec (CascadeClasses.dd
              CascadeClasses.Ltr.s.vec (PsiLv L (truncLv Y (J + 1)) 0)) y)) x
        - L.N * (L.c2 x.1 * CascadeClasses.dd CascadeClasses.Ltr.s.vec
            (lvV (truncLv Y (J + 1)) 0) x) := by
      funext x
      change CascadeClasses.dd CascadeClasses.Ltr.t.vec (fun y ↦ L.N ^ 2 * L.kap y.1
          * CascadeClasses.dd CascadeClasses.Ltr.s.vec
            (CascadeClasses.dd CascadeClasses.Ltr.s.vec (PsiLv L (truncLv Y (J + 1)) 0)) y) x
        - L.N * L.c2 x.1 * CascadeClasses.dd CascadeClasses.Ltr.s.vec
            (lvV (truncLv Y (J + 1)) 0) x = _
      rw [mul_assoc]
      have : (fun y : CascadeClasses.P3 ↦ L.N ^ 2 * L.kap y.1
          * CascadeClasses.dd CascadeClasses.Ltr.s.vec
            (CascadeClasses.dd CascadeClasses.Ltr.s.vec (PsiLv L (truncLv Y (J + 1)) 0)) y)
          = fun y ↦ L.N ^ 2 * (L.kap y.1 * CascadeClasses.dd CascadeClasses.Ltr.s.vec
            (CascadeClasses.dd CascadeClasses.Ltr.s.vec (PsiLv L (truncLv Y (J + 1)) 0)) y) := by
        grind
      rw [this]
    rw [hfun]; exact h

/-- In a level setting the two ramp sources vanish for `|a| > ℓ`. -/
private theorem cr_rows_offA {D : CascadeClasses.Frame} {L : LayerCoeffs} {M Minv : ℝ → Mat2}
    {ζ G : ℝ → R2} {w Θ Ωh PΘ PΩ F : ℝ → ℝ} {f : R2 → ℝ} {ah bh : ℝ → ℝ} {J : ℕ} {Y : ℕ → LevelPair}
    (hset : LevelSetting D L M Minv ζ G w Θ Ωh PΘ PΩ F f ah bh J Y) :
    CascadeClasses.OffTube D.ell (SthetaRamp L Y) ∧
      CascadeClasses.OffTube D.ell (SomegaRamp L Y) := by
  obtain ⟨hV, hW⟩ := CascadeIForcesStageAux.levels_offA hset 0 (Nat.zero_le J)
  have hΨ : CascadeClasses.OffTube D.ell (PsiLv L Y 0) := SourcesOffTube.OffTube.Psi L hW
  constructor
  · exact CascadeClasses.OffTube.add (CascadeClasses.OffTube.dd hV _)
      (CascadeClasses.OffTube.mul_right (CascadeClasses.OffTube.dd hΨ _) _)
  · exact CascadeClasses.OffTube.sub
      (CascadeClasses.OffTube.dd (CascadeClasses.OffTube.mul_right
        (CascadeClasses.OffTube.dd (CascadeClasses.OffTube.dd hΨ _) _) _) _)
      (CascadeClasses.OffTube.mul_right (CascadeClasses.OffTube.dd hV _) _)

/-- Under the cascade lemma hypotheses, at every order `kk ≤ k_m` the ramp sources lie in `YMem`
with weight 1 and amplitudes `rampThetaConst N^(-k_m-6) piL` and `rampOmegaConst N^(-k_m-5) piL`. -/
theorem ramp_rows_mem (W : LemmaSWindows) (Lc : CascadeLetters) (P : DesignParams)
    (B : ProfileBounds) (ε N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ)
    (Cb Cprime cj CRc : ℕ → ℝ) (K : ℝ) (Θb Ψb : ℝ → R2 → ℝ) (LC : LevelTableCoeffs)
    (rfrak : ℕ → ℝ) (L : LayerCoeffs) (Minv : ℝ → Mat2) (ah bh : ℝ → ℝ)
    (Sc : CascadeClasses.Scales) (Y : ℕ → LevelPair)
    (hhyp :
      CascadeLemmaHyp W Lc P B ε N1 k S m Cb Cprime cj CRc K Θb Ψb LC rfrak L Minv ah bh Sc Y)
    (kk : ℕ) (hkk : kk ≤ k m) :
    CascadeClasses.YMem Sc.toFrame (fun _ ↦ 1)
        (rampThetaConst ε B Cprime kk * (Sc.N ^ (-((k m : ℕ) : ℝ) - 6) * Sc.toFrame.piL)) kk
        (SthetaRamp L Y) ∧
    CascadeClasses.YMem Sc.toFrame (fun _ ↦ 1)
        (rampOmegaConst ε B Cprime kk * (Sc.N ^ (-((k m : ℕ) : ℝ) - 5) * Sc.toFrame.piL)) kk
        (SomegaRamp L Y) := by
  obtain ⟨hcasc, -, hSc, hpins, -, hset⟩ := hhyp
  have hbase := hcasc.1
  have hSc' := hSc
  obtain ⟨⟨_, htin, hT, _, hpi, -⟩, hN, hσ, -, -⟩ := hSc'
  obtain ⟨hLN, hLσ, -, -⟩ := hpins
  have hdata := hset.data
  obtain ⟨hadm, hB⟩ := hbase.h1
  have hkR : kk + 1 ≤ rStar k m := by change kk + 1 ≤ 9 * k m + 41; omega
  have hI : Sc.toFrame.I = S.Iwin m := by
    change Ico Sc.tin Sc.Tstar = Ico (S.tIn m) S.Tstar; rw [htin, hT]
  have hPg : 0 ≤ gaugePi P N1 m := (inv_pos.2 hbase.ell_pos).le.trans hbase.h0p.ellInv_le
  have hpi' : Sc.piL = gaugePi P N1 m := hpi
  have hNpos : 0 < Sc.N := zero_lt_one.trans Sc.one_lt_N
  obtain ⟨⟨hθs, hθ0, hθI⟩, ⟨hωs, hω0, hωI⟩⟩ := cr_factors hbase hSc hset
  obtain ⟨hθb, hθz⟩ := cr_factor_bounds hbase hSc 0 hθs hθI hkR
  obtain ⟨hωb, hωz⟩ := cr_factor_bounds hbase hSc 1 hωs hωI hkR
  obtain ⟨⟨hF, hFper, hFb⟩, ⟨hdF, hdFper, hdFb⟩⟩ := cr_profileF hadm hB kk
  obtain ⟨hg, hgs, hgb⟩ := cr_profileG Sc.toFrame hadm hB hdata.f_zero kk
  have hKnn : 0 ≤ 2 ^ kk * Cbar B.etaN (kk + 1) * Cbar Cprime kk * rampY0Const ε
      * Sc.N ^ (-((k m : ℕ) : ℝ) - 6) := by
    have := Cbar_nonneg B.etaN (kk + 1); have := Cbar_nonneg Cprime kk
    have := rampY0Const_nonneg ε
    have : 0 ≤ Sc.N ^ (-((k m : ℕ) : ℝ) - 6) := Real.rpow_nonneg hNpos.le _
    positivity
  have hFnn := Cbar_nonneg B.FN kk
  have hdFnn := Cbar_nonneg B.FN (kk + 1)
  have hqθ := CascIIIRampAux.casc_iii_ramp_mem Sc (rampWin P N1 k S m)
    (amp := fun _ ↦ (1 : ℝ)) (Aamp := 1) hKnn zero_le_one hFnn hθs hθ0 contDiffOn_const hθb hθz
    (fun j _ t _ _ ↦ by
      have := cr_iteratedDeriv_const_le (1 : ℝ) Sc.toFrame.one_le_piL j t
      rwa [abs_one] at this)
    hF hFper hFb hg hgs hgb
  have hqω := CascIIIRampAux.casc_iii_ramp_mem Sc (rampWin P N1 k S m)
    (amp := fun _ ↦ L.N / L.sigma) (Aamp := |L.N / L.sigma|) hKnn (abs_nonneg _) hdFnn hωs hω0
    contDiffOn_const hωb hωz
    (fun j _ t _ _ ↦ cr_iteratedDeriv_const_le _ Sc.toFrame.one_le_piL j t)
    hdF hdFper hdFb hg hgs hgb
  obtain ⟨hgθ, hgω⟩ := cr_rows_good hset
  obtain ⟨hoθ, hoω⟩ := cr_rows_offA hset
  have hslab_eq : ∀ z ∈ Sc.toFrame.slab,
      (SthetaRamp L Y z = cTheta P N1 k S m ah z.1 * (fun _ : ℝ ↦ (1 : ℝ)) z.1 * P.F z.2.1
          * P.fBump (Sc.toFrame.ell⁻¹ • z.2.2)) ∧
      (SomegaRamp L Y z = cOmega P N1 k S m bh z.1 * (fun _ : ℝ ↦ L.N / L.sigma) z.1
          * deriv P.F z.2.1 * P.fBump (Sc.toFrame.ell⁻¹ • z.2.2)) := by
    intro z hz
    rcases lt_or_ge z.1 Sc.toFrame.tin with hlt | hge
    · rw [hgθ.early z hlt.le, hgω.early z hlt.le, hθ0 z.1 hlt.le, hω0 z.1 hlt.le]; simp
    · have hzI : z.1 ∈ Sc.toFrame.I := ⟨hge, hz.2⟩
      have hzIw : z.1 ∈ S.Iwin m := hI ▸ hzI
      rw [LevelExpansionCore.ramp_theta hset hzI, LevelExpansionCore.ramp_omega hset hzI,
        hθI z.1 hzIw, hωI z.1 hzIw, Cascade.PropagatorBoundStatement.p51c_Ytop_apply0,
        Cascade.PropagatorBoundStatement.p51c_Ytop_apply1, show Sc.toFrame.ell =
          Sc.toFrame.ell from rfl]
      constructor
      · simp only [gLift]; ring
      · simp only [gLift]; ring
  have ht0lt : ∀ x : CascadeClasses.P3, x.1 ∈ Sc.toFrame.I → x ∈ Sc.toFrame.slab :=
    fun x hx ↦ ⟨Sc.toFrame.t0_lt_tin.trans_le hx.1, hx.2⟩
  have hYθ : YMem Sc.toFrame (fun _ ↦ 1) _ kk (SthetaRamp L Y) :=
    ⟨⟨hgθ.smooth, hgθ.periodic, fun w hw x hxI hxa ↦ by
      rw [CascadeClasses.iter_congr Sc.toFrame.isOpen_slab
        (fun z hz ↦ (hslab_eq z hz).1) w (ht0lt x hxI)]
      exact hqθ.bound w hw x hxI hxa⟩, fun x hx ↦ hoθ x hx, hgθ.early⟩
  have hYω : YMem Sc.toFrame (fun _ ↦ 1) _ kk (SomegaRamp L Y) :=
    ⟨⟨hgω.smooth, hgω.periodic, fun w hw x hxI hxa ↦ by
      rw [CascadeClasses.iter_congr Sc.toFrame.isOpen_slab
        (fun z hz ↦ (hslab_eq z hz).2) w (ht0lt x hxI)]
      exact hqω.bound w hw x hxI hxa⟩, fun x hx ↦ hoω x hx, hgω.early⟩
  have hratio :
      |L.N / L.sigma| * Sc.N ^ (-((k m : ℕ) : ℝ) - 6) ≤ Sc.N ^ (-((k m : ℕ) : ℝ) - 5) := by
    rw [hLN, hLσ, ← hN, ← hσ, abs_of_pos (div_pos hNpos (zero_lt_one.trans_le Sc.one_le_sigma))]
    have h1 : Sc.N / Sc.sigma ≤ Sc.N := div_le_self hNpos.le Sc.one_le_sigma
    have h2 : Sc.N * Sc.N ^ (-((k m : ℕ) : ℝ) - 6) = Sc.N ^ (-((k m : ℕ) : ℝ) - 5) := by
      rw [show (-((k m : ℕ) : ℝ) - 5) = 1 + (-((k m : ℕ) : ℝ) - 6) by ring, Real.rpow_add hNpos,
        Real.rpow_one]
    calc Sc.N / Sc.sigma * Sc.N ^ (-((k m : ℕ) : ℝ) - 6) ≤ Sc.N * Sc.N ^ (-((k m : ℕ) : ℝ) - 6) :=
        mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hNpos.le _)
      _ = _ := h2
  refine ⟨(hYθ.mono (fun _ _ ↦ zero_le_one) (le_of_eq ?_) le_rfl),
    (hYω.mono (fun _ _ ↦ zero_le_one) ?_ le_rfl)⟩
  · show 2 ^ kk * ((2 ^ kk * Cbar B.etaN (kk + 1) * Cbar Cprime kk * rampY0Const ε
        * Sc.N ^ (-((k m : ℕ) : ℝ) - 6)) * Sc.piL) * 1 * Cbar B.FN kk * Cbar B.fN kk
      = rampThetaConst ε B Cprime kk * (Sc.N ^ (-((k m : ℕ) : ℝ) - 6) * Sc.toFrame.piL)
    unfold rampThetaConst
    show _ = _ * (_ * Sc.piL)
    ring
  · show 2 ^ kk * ((2 ^ kk * Cbar B.etaN (kk + 1) * Cbar Cprime kk * rampY0Const ε
        * Sc.N ^ (-((k m : ℕ) : ℝ) - 6)) * Sc.piL) * |L.N / L.sigma| * Cbar B.FN (kk + 1)
        * Cbar B.fN kk
      ≤ rampOmegaConst ε B Cprime kk * (Sc.N ^ (-((k m : ℕ) : ℝ) - 5) * Sc.toFrame.piL)
    unfold rampOmegaConst
    show _ ≤ _ * (_ * Sc.piL)
    have hpiL : 0 ≤ Sc.piL := hpi' ▸ hPg
    have := Cbar_nonneg B.etaN (kk + 1); have := Cbar_nonneg Cprime kk
    have := rampY0Const_nonneg ε; have := Cbar_nonneg B.fN kk
    calc 2 ^ kk * ((2 ^ kk * Cbar B.etaN (kk + 1) * Cbar Cprime kk * rampY0Const ε
          * Sc.N ^ (-((k m : ℕ) : ℝ) - 6)) * Sc.piL) * |L.N / L.sigma| * Cbar B.FN (kk + 1)
          * Cbar B.fN kk
        = 2 ^ kk * (2 ^ kk * Cbar B.etaN (kk + 1) * Cbar Cprime kk * rampY0Const ε)
          * Cbar B.FN (kk + 1) * Cbar B.fN kk
          * ((|L.N / L.sigma| * Sc.N ^ (-((k m : ℕ) : ℝ) - 6)) * Sc.piL) := by ring
      _ ≤ 2 ^ kk * (2 ^ kk * Cbar B.etaN (kk + 1) * Cbar Cprime kk * rampY0Const ε)
          * Cbar B.FN (kk + 1) * Cbar B.fN kk
          * (Sc.N ^ (-((k m : ℕ) : ℝ) - 5) * Sc.piL) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hratio hpiL) (by positivity)

end AffineCore.Construction.Cascade.CascIIIRampRowsAux
