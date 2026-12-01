/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.CosineBound

public import AffineCore.Skeleton.Statement.StageAnalysis.Reduction
import AffineCore.Framework.ODE.Along
import AffineCore.Skeleton.Framework.StageAux.RecoverS
import AffineCore.Skeleton.Framework.StageAux.ReadoutAlong
import AffineCore.Skeleton.Framework.StageAux.Bridge
import AffineCore.Skeleton.Framework.StageAux.FrameAlongRun
import AffineCore.Skeleton.Framework.StageAux.SteerBoxesState
import AffineCore.Skeleton.Proofs.StageAnalysis.TiltRates

/-!
# The read-off steer model on the readout

Lemma 4.14 reduces the steer of stage `m ≥ 2` to the model `steerSystemOf`, read off the readout in
the clock `τ = Γ (t - tOne)`. The model solves its equations: M1 for the top length `χ`
(`eqM1_steerSystemOf`), M2 for the normalized vorticity `W` of the layer below on the first unit of
time and on the dip (`eqM2a`, `eqM2b`), M3 for the normalized slope `v` (`eqM3a`, `eqM3b`) and M4
for `logP` (`eqM4_steerSystemOf`), all gathered in `reducedEqs_steerSystemOf`. The readout
derivatives behind them are `hasDerivAt_chi_loop`, `hasDerivAt_Wsh_loop` and `hasDerivAt_vsh_loop`.

We also prove continuity of the model data, the envelope and the starting data of the model
(`steerEnvelope_steerSystemOf`, `steerData_steerSystemOf`), and bounds on the model coefficients
`c1` to `c4` and `d1` to `d4` from windows on `kappa`, `epsA`, the tilt and `calGold`.
-/

public section

noncomputable section

open Set
open BoussinesqBlowup

namespace AffineCore.Skeleton.StageAux.SteerSystemBridge

open SkeletonReadout ReadoutAlong
open AffineCore.StageAnalysis

/-- `Γ_m = σ_{m-1} sin s_m` on any readout. -/
theorem Gam_eq_sigma_mul_sinTilt (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout)
    (m : ℕ) : S.Gam P N1 k m = S.sigma (m - 1) * sinTilt P N1 k S m := by rfl

/-- A nonzero `Γ_m = σ_{m-1} sin s_m` has both factors nonzero. -/
private theorem sigma_ne_zero_and_sinTilt_ne_zero {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} {m : ℕ} (hΓ : S.Gam P N1 k m ≠ 0) :
    S.sigma (m - 1) ≠ 0 ∧ sinTilt P N1 k S m ≠ 0 := by
  rw [Gam_eq_sigma_mul_sinTilt] at hΓ
  exact mul_ne_zero_iff.1 hΓ

/-- The derivative of the top length on the readout: with the ramps of the older layers at `1`,
`χ' = χ E2 + kappa cos ϑ Omega_{m-1}`. -/
private theorem hasDerivAt_chi_loop {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout}
    {m : ℕ} {t : ℝ} (hm : 2 ≤ m)
    (hcoh : ∀ s, S.zeta m s = Mat2.cotrans (S.M m s) (S.p m))
    (hM : HasDerivAt (S.M m) ((S.Dbelow P N1 k m t).comp (S.M m t)) t)
    (hdet : Mat2.det (S.M m t) ≠ 0) (hζ : S.zeta m t ≠ 0)
    (htilt : S.zeta m t = ‖S.zeta m t‖ • Mat2.unitAt (S.phi m t))
    (hramp : ∀ i ∈ Finset.Ico 1 m, S.ramp P N1 k i t = 1) :
    HasDerivAt (chi S m)
      (chi S m t * S.E2 m t + kappa S m t * Real.cos (S.vartheta m t) * S.Omega (m - 1) t) t := by
  have hz := readout_hasDerivAt_zeta hcoh hM hdet
  have hn := Mat2.hasDerivAt_norm_plane hz hζ
  have hfun : chi S m = fun s ↦ ‖S.zeta m s‖ := rfl
  rw [hfun]
  refine hn.congr_deriv ?_
  have hnz : ‖S.zeta m t‖ ≠ 0 := norm_ne_zero_iff.2 hζ
  rw [inner_neg_right, readout_inner_transpose_Dbelow_angles S P N1 k m t _ _ htilt]
  have hsum : ∑ i ∈ Finset.Ico 1 m, S.ramp P N1 k i t * S.Omega i t *
      (Real.sin (S.phi m t - S.phi i t) * Real.cos (S.phi m t - S.phi i t)) =
      S.E2 m t + S.Omega (m - 1) t * Real.sin (S.vartheta m t) * Real.cos (S.vartheta m t) := by
    have hsplit : Finset.Ico 1 m = Finset.Ico 1 (m - 1 + 1) := by rfl
    rw [hsplit, Finset.sum_Ico_succ_top (by omega), readout_vartheta_eq_phi_sub S hm]
    congr 1
    · unfold SkeletonReadout.E2
      have hIcc : Finset.Icc 1 (m - 2) = Finset.Ico 1 (m - 1) := by rfl
      rw [hIcc]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi1 : 1 ≤ i := (Finset.mem_Ico.1 hi).1
      rw [hramp i (Finset.mem_Ico.2 ⟨hi1, by have := (Finset.mem_Ico.1 hi).2; omega⟩),
        StageAnalysis.TiltRatesStatement.thetaPair_eq S hi1 (by omega)]
      ring
    · rw [hramp (m - 1) (Finset.mem_Ico.2 ⟨by omega, by omega⟩)]
      ring
  rw [hsum]
  have hκ : kappa S m t = ‖S.zeta m t‖ * Real.sin (S.vartheta m t) := by
    unfold kappa SkeletonReadout.rho
    rw [Real.exp_log (norm_pos_iff.2 hζ)]
  rw [hκ]
  beta_reduce
  field_simp

/-- The model equation M1: on the model interval `χ' = c1 W + d1`, given the flow law of `M_m`, an
invertible flow map, a nonzero covector in polar form and the older ramps at `1` on the steer. -/
theorem eqM1_steerSystemOf {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ}
    {lam t' : ℝ} (hm : 2 ≤ m) (hΓ : 0 < S.Gam P N1 k m)
    (hcoh : ∀ s, S.zeta m s = Mat2.cotrans (S.M m s) (S.p m))
    (hM : ∀ t ∈ Ioo (S.tOne m) t',
      HasDerivAt (S.M m) ((S.Dbelow P N1 k m t).comp (S.M m t)) t)
    (hdet : ∀ t ∈ Ioo (S.tOne m) t', Mat2.det (S.M m t) ≠ 0)
    (hζ : ∀ t ∈ Ioo (S.tOne m) t', S.zeta m t ≠ 0)
    (htilt : ∀ t ∈ Ioo (S.tOne m) t', S.zeta m t = ‖S.zeta m t‖ • Mat2.unitAt (S.phi m t))
    (hramp : ∀ t ∈ Ioo (S.tOne m) t', ∀ i ∈ Finset.Ico 1 m, S.ramp P N1 k i t = 1) :
    ∀ τ ∈ Ioo 0 (steerSystemOf P N1 k S m lam t').tauEnd,
      HasDerivAt (steerSystemOf P N1 k S m lam t').chi
        ((steerSystemOf P N1 k S m lam t').c1 τ * (steerSystemOf P N1 k S m lam t').W τ +
          (steerSystemOf P N1 k S m lam t').d1 τ) τ := by
  intro τ hτ
  have ht : steerTime P N1 k S m τ ∈ Ioo (S.tOne m) t' :=
    RecoverS.timeOf_mem_Ioo hΓ hτ
  have hloop := hasDerivAt_chi_loop hm hcoh (hM _ ht) (hdet _ ht) (hζ _ ht) (htilt _ ht)
    (hramp _ ht)
  have h := RecoverS.hasDerivAt_rescale (t₁ := S.tOne m) (Γ := S.Gam P N1 k m) (τ := τ) hloop
  obtain ⟨hσ, hκ₀⟩ := sigma_ne_zero_and_sinTilt_ne_zero hΓ.ne'
  rw [RecoverS.M1_coefficients hσ hκ₀ (Gam_eq_sigma_mul_sinTilt P N1 k S m)] at h
  exact h

/-- The vorticity of the layer below has derivative `Aamp_{m-1} sin(ϑ_m - φ_m)`. -/
private theorem hasDerivAt_Omega_prev_loop {P : DesignParams} {N1 : ℝ} {S : SkeletonReadout}
    {m : ℕ} {t : ℝ} (hm : 2 ≤ m)
    (hΩ : HasDerivAt (S.Omega (m - 1)) (S.bcoef P N1 (m - 1) t * S.Theta (m - 1) t) t)
    (htiltp : S.zeta (m - 1) t = ‖S.zeta (m - 1) t‖ • Mat2.unitAt (S.phi (m - 1) t)) :
    HasDerivAt (S.Omega (m - 1))
      (S.Aamp P N1 (m - 1) t * Real.sin (S.vartheta m t - S.phi m t)) t := by
  refine hΩ.congr_deriv ?_
  have h1 : m - 1 ≠ 0 := by omega
  have hφ : S.phi (m - 1) t = -(S.vartheta m t - S.phi m t) := by
    rw [readout_vartheta_eq_phi_sub S hm]; ring
  simp only [SkeletonReadout.bcoef, SkeletonReadout.Aamp, SkeletonReadout.Pamp, h1, ite_false]
  rw [readout_zeta_one_of_tilt htiltp, hφ, Real.sin_neg]
  ring

/-- `Aamp_{m-1} = (1 + epsA) σ_{m-1}^2`. -/
private theorem Aamp_prev_eq {P : DesignParams} {N1 : ℝ} {S : SkeletonReadout} {m : ℕ} {t : ℝ}
    (hσ : S.sigma (m - 1) ≠ 0) :
    S.Aamp P N1 (m - 1) t = (1 + epsA P N1 S m t) * S.sigma (m - 1) ^ 2 := by
  unfold epsA
  field_simp
  ring

/-- The steering curve in model time: `ζ_0(tOne)(1 - eta τ) - lam ‖ζ(tOne)‖ eta2(Lam (τ - 1))`. -/
private theorem ZsteerAt_steerTime {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout}
    {m : ℕ} (hΓ : S.Gam P N1 k m ≠ 0) (lam τ : ℝ) :
    S.ZsteerAt P N1 k m lam (steerTime P N1 k S m τ) =
      (S.zeta m (S.tOne m)) 0 * (1 - P.eta τ) -
        lam * ‖S.zeta m (S.tOne m)‖ * P.eta2 (SkeletonReadout.Lam P N1 k m * (τ - 1)) := by
  unfold SkeletonReadout.ZsteerAt steerTime
  have h1 : S.Gam P N1 k m * (S.tOne m + τ / S.Gam P N1 k m - S.tOne m) = τ := by grind
  have h2 : SkeletonReadout.Lam P N1 k m * S.Gam P N1 k m *
      (S.tOne m + τ / S.Gam P N1 k m - S.tOne m - (S.Gam P N1 k m)⁻¹) =
      SkeletonReadout.Lam P N1 k m * (τ - 1) := by grind
  rw [h1, h2]

/-- `ζ_0(tOne) = kappa(tOne)(1 + e4)`. -/
private theorem zeta_one_tOne_eq {S : SkeletonReadout} {m : ℕ} (hκ : kappa S m (S.tOne m) ≠ 0) :
    (S.zeta m (S.tOne m)) 0 = kappa S m (S.tOne m) * (1 + e4 S m) := by
  unfold e4; field_simp; ring

/-- On the first unit of model time the steering curve is `kappa(tOne)(1 + e4)(1 - eta τ)`, when
`eta2` vanishes on `(-∞, 0]`. -/
theorem ZsteerAt_first {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ}
    (hΓ : S.Gam P N1 k m ≠ 0) (hΛ : 0 ≤ SkeletonReadout.Lam P N1 k m)
    (hη₂ : ∀ y ≤ 0, P.eta2 y = 0) (hκ : kappa S m (S.tOne m) ≠ 0) {lam τ : ℝ} (hτ : τ ≤ 1) :
    S.ZsteerAt P N1 k m lam (steerTime P N1 k S m τ) =
      kappa S m (S.tOne m) * (1 + e4 S m) * (1 - P.eta τ) := by
  rw [ZsteerAt_steerTime hΓ, hη₂ _ (mul_nonpos_of_nonneg_of_nonpos hΛ (by linarith)),
    zeta_one_tOne_eq hκ]
  ring

/-- On the dip, `τ ≥ 1`, the steering curve is `-μ Lam sin s · chiOne · eta2(Lam (τ - 1))`, with `μ`
the normalized kick. -/
theorem ZsteerAt_dip {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ}
    (hΓ : S.Gam P N1 k m ≠ 0) (hΛ : SkeletonReadout.Lam P N1 k m ≠ 0)
    (hη : ∀ s ≥ 1, P.eta s = 1) {lam τ : ℝ} (hτ : 1 ≤ τ) :
    S.ZsteerAt P N1 k m lam (steerTime P N1 k S m τ) =
      -(muSteer P N1 k S m lam * SkeletonReadout.Lam P N1 k m * sinTilt P N1 k S m) * chiOne S m *
        P.eta2 (SkeletonReadout.Lam P N1 k m * (τ - 1)) := by
  have hκ₀ := (sigma_ne_zero_and_sinTilt_ne_zero hΓ).2
  rw [ZsteerAt_steerTime hΓ, hη _ hτ]
  unfold muSteer chiOne
  field_simp
  ring

/-- The derivative of `W = Omega_{m-1} / σ_{m-1}` on a steer that follows the prescription, split
into the main term `(kappa - Zsteer) / χ` and a remainder of second order in the angles. -/
private theorem hasDerivAt_Wsh_loop {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout}
    {m : ℕ} {lam t : ℝ} (hm : 2 ≤ m)
    (hΩ : HasDerivAt (S.Omega (m - 1)) (S.bcoef P N1 (m - 1) t * S.Theta (m - 1) t) t)
    (htiltp : S.zeta (m - 1) t = ‖S.zeta (m - 1) t‖ • Mat2.unitAt (S.phi (m - 1) t))
    (htilt : S.zeta m t = ‖S.zeta m t‖ • Mat2.unitAt (S.phi m t))
    (hsteer : (S.zeta m t) 0 = S.ZsteerAt P N1 k m lam t) (hζ : S.zeta m t ≠ 0) :
    HasDerivAt (Wsh S m)
      (S.Aamp P N1 (m - 1) t *
        ((kappa S m t - S.ZsteerAt P N1 k m lam t) / chi S m t +
          (S.ZsteerAt P N1 k m lam t * (1 - Real.cos (S.vartheta m t)) -
            kappa S m t * (1 - Real.cos (S.phi m t))) / chi S m t) / S.sigma (m - 1)) t := by
  have h := (hasDerivAt_Omega_prev_loop hm hΩ htiltp).div_const (S.sigma (m - 1))
  have hfun : Wsh S m = fun s ↦ S.Omega (m - 1) s / S.sigma (m - 1) := rfl
  rw [hfun]
  refine h.congr_deriv ?_
  have hχ : chi S m t ≠ 0 := norm_ne_zero_iff.2 hζ
  have hφ : Real.sin (S.phi m t) = S.ZsteerAt P N1 k m lam t / chi S m t := by
    rw [← hsteer, readout_zeta_one_of_tilt htilt]; unfold chi; field_simp
  have hϑ : Real.sin (S.vartheta m t) = kappa S m t / chi S m t := by
    unfold kappa chi SkeletonReadout.rho
    rw [Real.exp_log (norm_pos_iff.2 hζ)]; field_simp
  rw [RecoverS.sin_sub_of_readings hχ hφ hϑ, RecoverS.angle_remainder_split]

/-- The model equation M2 on the first unit of model time: `W' = c2 gsteerFirst / χ + d2`. -/
theorem eqM2a_steerSystemOf {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout}
    {m : ℕ} {lam t' : ℝ} (hm : 2 ≤ m) (hΓ : 0 < S.Gam P N1 k m)
    (hΛ : 0 ≤ SkeletonReadout.Lam P N1 k m) (hη₂ : ∀ y ≤ 0, P.eta2 y = 0)
    (hκ1 : kappa S m (S.tOne m) ≠ 0)
    (hΩ : ∀ t ∈ Ioo (S.tOne m) t',
      HasDerivAt (S.Omega (m - 1)) (S.bcoef P N1 (m - 1) t * S.Theta (m - 1) t) t)
    (htiltp : ∀ t ∈ Ioo (S.tOne m) t',
      S.zeta (m - 1) t = ‖S.zeta (m - 1) t‖ • Mat2.unitAt (S.phi (m - 1) t))
    (htilt : ∀ t ∈ Ioo (S.tOne m) t', S.zeta m t = ‖S.zeta m t‖ • Mat2.unitAt (S.phi m t))
    (hsteer : ∀ t ∈ Ioo (S.tOne m) t', (S.zeta m t) 0 = S.ZsteerAt P N1 k m lam t)
    (hζ : ∀ t ∈ Ioo (S.tOne m) t', S.zeta m t ≠ 0)
    (hκ : ∀ t ∈ Ioo (S.tOne m) t', kappa S m t ≠ 0) :
    ∀ τ ∈ Ioo 0 (min 1 (steerSystemOf P N1 k S m lam t').tauEnd),
      HasDerivAt (steerSystemOf P N1 k S m lam t').W
        ((steerSystemOf P N1 k S m lam t').c2 τ *
            (steerSystemOf P N1 k S m lam t').gsteerFirst ⟨P.eta, P.eta2⟩ τ /
            (steerSystemOf P N1 k S m lam t').chi τ +
          (steerSystemOf P N1 k S m lam t').d2 τ) τ := by
  intro τ hτ
  have hτ' : τ ∈ Ioo 0 (steerSystemOf P N1 k S m lam t').tauEnd :=
    ⟨hτ.1, lt_of_lt_of_le hτ.2 (min_le_right _ _)⟩
  have hτ1 : τ ≤ 1 := (le_min_iff.1 hτ.2.le).1
  have ht : steerTime P N1 k S m τ ∈ Ioo (S.tOne m) t' := RecoverS.timeOf_mem_Ioo hΓ hτ'
  have hloop := hasDerivAt_Wsh_loop hm (hΩ _ ht) (htiltp _ ht) (htilt _ ht) (hsteer _ ht) (hζ _ ht)
  have h := RecoverS.hasDerivAt_rescale (f := Wsh S m) (t₁ := S.tOne m) (Γ := S.Gam P N1 k m)
    (τ := τ) hloop
  refine h.congr_deriv ?_
  have hκt := hκ _ ht
  have hχt : chi S m (steerTime P N1 k S m τ) ≠ 0 := norm_ne_zero_iff.2 (hζ _ ht)
  obtain ⟨hσ, hκ₀⟩ := sigma_ne_zero_and_sinTilt_ne_zero hΓ.ne'
  simp only [steerSystemOf, SteerSystem.gsteerFirst, coefC2, coefD2, coefD3]
  rw [Aamp_prev_eq hσ, ZsteerAt_first hΓ.ne' hΛ hη₂ hκ1 hτ1, Gam_eq_sigma_mul_sinTilt]
  field_simp
  ring

/-- The model equation M2 on the dip: `W' = c2 gsteerDip / χ + d2`. -/
theorem eqM2b_steerSystemOf {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout}
    {m : ℕ} {lam t' : ℝ} (hm : 2 ≤ m) (hΓ : 0 < S.Gam P N1 k m)
    (hΛ : SkeletonReadout.Lam P N1 k m ≠ 0) (hη : ∀ s ≥ 1, P.eta s = 1)
    (hΩ : ∀ t ∈ Ioo (S.tOne m) t',
      HasDerivAt (S.Omega (m - 1)) (S.bcoef P N1 (m - 1) t * S.Theta (m - 1) t) t)
    (htiltp : ∀ t ∈ Ioo (S.tOne m) t',
      S.zeta (m - 1) t = ‖S.zeta (m - 1) t‖ • Mat2.unitAt (S.phi (m - 1) t))
    (htilt : ∀ t ∈ Ioo (S.tOne m) t', S.zeta m t = ‖S.zeta m t‖ • Mat2.unitAt (S.phi m t))
    (hsteer : ∀ t ∈ Ioo (S.tOne m) t', (S.zeta m t) 0 = S.ZsteerAt P N1 k m lam t)
    (hζ : ∀ t ∈ Ioo (S.tOne m) t', S.zeta m t ≠ 0)
    (hκ : ∀ t ∈ Ioo (S.tOne m) t', kappa S m t ≠ 0) :
    ∀ τ ∈ Ioo 1 (steerSystemOf P N1 k S m lam t').tauEnd,
      HasDerivAt (steerSystemOf P N1 k S m lam t').W
        ((steerSystemOf P N1 k S m lam t').c2 τ *
            (steerSystemOf P N1 k S m lam t').gsteerDip ⟨P.eta, P.eta2⟩ τ /
            (steerSystemOf P N1 k S m lam t').chi τ +
          (steerSystemOf P N1 k S m lam t').d2 τ) τ := by
  intro τ hτ
  have hτ' : τ ∈ Ioo 0 (steerSystemOf P N1 k S m lam t').tauEnd := ⟨zero_lt_one.trans hτ.1, hτ.2⟩
  have ht : steerTime P N1 k S m τ ∈ Ioo (S.tOne m) t' := RecoverS.timeOf_mem_Ioo hΓ hτ'
  have hloop := hasDerivAt_Wsh_loop hm (hΩ _ ht) (htiltp _ ht) (htilt _ ht) (hsteer _ ht) (hζ _ ht)
  have h := RecoverS.hasDerivAt_rescale (f := Wsh S m) (t₁ := S.tOne m) (Γ := S.Gam P N1 k m)
    (τ := τ) hloop
  refine h.congr_deriv ?_
  have hκt := hκ _ ht
  have hχt : chi S m (steerTime P N1 k S m τ) ≠ 0 := norm_ne_zero_iff.2 (hζ _ ht)
  obtain ⟨hσ, hκ₀⟩ := sigma_ne_zero_and_sinTilt_ne_zero hΓ.ne'
  simp only [steerSystemOf, SteerSystem.gsteerDip, coefC2, coefC3, coefD2]
  rw [Aamp_prev_eq hσ, ZsteerAt_dip hΓ.ne' hΛ hη hτ.1.le, Gam_eq_sigma_mul_sinTilt]
  field_simp
  ring

/-- The normalized slope `vsh = σ_{m-1} slope / (N chiOne)` has derivative
`σ_{m-1} (b - a slope^2) / (N chiOne)`. -/
private theorem hasDerivAt_vsh_loop {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout}
    {m : ℕ} {t : ℝ} (hΘ : HasDerivAt (S.Theta m) (S.acoef P N1 k m t * S.Omega m t) t)
    (hΩ : HasDerivAt (S.Omega m) (S.bcoef P N1 m t * S.Theta m t) t) (hΘne : S.Theta m t ≠ 0) :
    HasDerivAt (vsh P N1 S m)
      (S.sigma (m - 1) * (S.bcoef P N1 m t - S.acoef P N1 k m t * S.slope m t ^ 2) /
        (N P N1 m * chiOne S m)) t := by
  have h := ((readout_hasDerivAt_slope hΘ hΩ hΘne).const_mul (S.sigma (m - 1))).div_const
    (N P N1 m * chiOne S m)
  have hfun : vsh P N1 S m = fun s ↦ S.sigma (m - 1) * S.slope m s / (N P N1 m * chiOne S m) :=
    rfl
  rw [hfun]
  exact h

/-- On a steer that follows the prescription, `b = N Zsteer`. -/
private theorem bcoef_eq_of_steer {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout}
    {m : ℕ} {lam t : ℝ} (hsteer : (S.zeta m t) 0 = S.ZsteerAt P N1 k m lam t) :
    S.bcoef P N1 m t = N P N1 m * S.ZsteerAt P N1 k m lam t := by
  unfold SkeletonReadout.bcoef; rw [hsteer]

/-- The model equation M3 on the first unit of model time: `v' = fsteerFirst - ksteer v^2`. -/
theorem eqM3a_steerSystemOf {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout}
    {m : ℕ} {lam t' : ℝ} (hΓ : 0 < S.Gam P N1 k m) (hN : N P N1 m ≠ 0) (hχ₁ : chiOne S m ≠ 0)
    (hΛ : 0 ≤ SkeletonReadout.Lam P N1 k m) (hη₂ : ∀ y ≤ 0, P.eta2 y = 0)
    (hκ1 : kappa S m (S.tOne m) ≠ 0)
    (hΘ : ∀ t ∈ Ioo (S.tOne m) t', HasDerivAt (S.Theta m) (S.acoef P N1 k m t * S.Omega m t) t)
    (hΩ : ∀ t ∈ Ioo (S.tOne m) t', HasDerivAt (S.Omega m) (S.bcoef P N1 m t * S.Theta m t) t)
    (hΘne : ∀ t ∈ Ioo (S.tOne m) t', S.Theta m t ≠ 0)
    (hsteer : ∀ t ∈ Ioo (S.tOne m) t', (S.zeta m t) 0 = S.ZsteerAt P N1 k m lam t)
    (hχ : ∀ t ∈ Ioo (S.tOne m) t', S.zeta m t ≠ 0) :
    ∀ τ ∈ Ioo 0 (min 1 (steerSystemOf P N1 k S m lam t').tauEnd),
      HasDerivAt (steerSystemOf P N1 k S m lam t').v
        ((steerSystemOf P N1 k S m lam t').fsteerFirst ⟨P.eta, P.eta2⟩ τ -
          (steerSystemOf P N1 k S m lam t').ksteer τ *
            (steerSystemOf P N1 k S m lam t').v τ ^ 2) τ := by
  intro τ hτ
  have hτ' : τ ∈ Ioo 0 (steerSystemOf P N1 k S m lam t').tauEnd :=
    ⟨hτ.1, lt_of_lt_of_le hτ.2 (min_le_right _ _)⟩
  have hτ1 : τ ≤ 1 := (le_min_iff.1 hτ.2.le).1
  have ht : steerTime P N1 k S m τ ∈ Ioo (S.tOne m) t' := RecoverS.timeOf_mem_Ioo hΓ hτ'
  have hloop := hasDerivAt_vsh_loop (hΘ _ ht) (hΩ _ ht) (hΘne _ ht)
  have h := RecoverS.hasDerivAt_rescale (f := vsh P N1 S m) (t₁ := S.tOne m)
    (Γ := S.Gam P N1 k m) (τ := τ) hloop
  refine h.congr_deriv ?_
  have hχt : chi S m (steerTime P N1 k S m τ) ≠ 0 := norm_ne_zero_iff.2 (hχ _ ht)
  obtain ⟨hσ, hκ₀⟩ := sigma_ne_zero_and_sinTilt_ne_zero hΓ.ne'
  simp only [steerSystemOf, SteerSystem.fsteerFirst, SteerSystem.ksteer, coefC4, coefD4, kLoop,
    coefC2, vsh]
  rw [bcoef_eq_of_steer (hsteer _ ht), ZsteerAt_first hΓ.ne' hΛ hη₂ hκ1 hτ1,
    Gam_eq_sigma_mul_sinTilt]
  field_simp
  ring

/-- The model equation M3 on the dip: `v' = fsteerDip - ksteer v^2`. -/
theorem eqM3b_steerSystemOf {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout}
    {m : ℕ} {lam t' : ℝ} (hΓ : 0 < S.Gam P N1 k m) (hN : N P N1 m ≠ 0) (hχ₁ : chiOne S m ≠ 0)
    (hΛ : SkeletonReadout.Lam P N1 k m ≠ 0) (hη : ∀ s ≥ 1, P.eta s = 1)
    (hΘ : ∀ t ∈ Ioo (S.tOne m) t', HasDerivAt (S.Theta m) (S.acoef P N1 k m t * S.Omega m t) t)
    (hΩ : ∀ t ∈ Ioo (S.tOne m) t', HasDerivAt (S.Omega m) (S.bcoef P N1 m t * S.Theta m t) t)
    (hΘne : ∀ t ∈ Ioo (S.tOne m) t', S.Theta m t ≠ 0)
    (hsteer : ∀ t ∈ Ioo (S.tOne m) t', (S.zeta m t) 0 = S.ZsteerAt P N1 k m lam t)
    (hχ : ∀ t ∈ Ioo (S.tOne m) t', S.zeta m t ≠ 0) :
    ∀ τ ∈ Ioo 1 (steerSystemOf P N1 k S m lam t').tauEnd,
      HasDerivAt (steerSystemOf P N1 k S m lam t').v
        ((steerSystemOf P N1 k S m lam t').fsteerDip ⟨P.eta, P.eta2⟩ τ -
          (steerSystemOf P N1 k S m lam t').ksteer τ *
            (steerSystemOf P N1 k S m lam t').v τ ^ 2) τ := by
  intro τ hτ
  have hτ' : τ ∈ Ioo 0 (steerSystemOf P N1 k S m lam t').tauEnd := ⟨zero_lt_one.trans hτ.1, hτ.2⟩
  have ht : steerTime P N1 k S m τ ∈ Ioo (S.tOne m) t' := RecoverS.timeOf_mem_Ioo hΓ hτ'
  have hloop := hasDerivAt_vsh_loop (hΘ _ ht) (hΩ _ ht) (hΘne _ ht)
  have h := RecoverS.hasDerivAt_rescale (f := vsh P N1 S m) (t₁ := S.tOne m)
    (Γ := S.Gam P N1 k m) (τ := τ) hloop
  refine h.congr_deriv ?_
  have hχt : chi S m (steerTime P N1 k S m τ) ≠ 0 := norm_ne_zero_iff.2 (hχ _ ht)
  obtain ⟨hσ, hκ₀⟩ := sigma_ne_zero_and_sinTilt_ne_zero hΓ.ne'
  simp only [steerSystemOf, SteerSystem.fsteerDip, SteerSystem.ksteer, coefD4, kLoop, coefC2, vsh]
  rw [bcoef_eq_of_steer (hsteer _ ht), ZsteerAt_dip hΓ.ne' hΛ hη hτ.1.le,
    Gam_eq_sigma_mul_sinTilt]
  unfold muSteer
  field_simp
  ring

/-- If `Θ' = a Ω` and `Θ < 0`, then `log(-Θ)` has derivative `a Ω / Θ`. -/
theorem hasDerivAt_log_negAmp {Θ Ω : ℝ → ℝ} {a t : ℝ} (hΘ : HasDerivAt Θ (a * Ω t) t)
    (hneg : Θ t < 0) :
    HasDerivAt (fun s ↦ Real.log (-Θ s)) (a * (Ω t / Θ t)) t := by
  have hne : -Θ t ≠ 0 := by linarith
  have h := hΘ.neg.log hne
  refine h.congr_deriv ?_
  change -(a * Ω t) / (-Θ t) = a * (Ω t / Θ t)
  rw [neg_div_neg_eq, mul_div_assoc]

/-- The algebra `(a N χ₁ / (σ Γ)) (σ u / (N χ₁)) = a u / Γ` behind the model equation M4. -/
theorem ktilde_mul_vsh {a u N χ₁ σ Γ : ℝ} (hσ : σ ≠ 0) (hN : N ≠ 0) (hχ₁ : χ₁ ≠ 0) :
    a * N * χ₁ / (σ * Γ) * (σ * u / (N * χ₁)) = a * u / Γ := by grind

/-- The model coefficient `ksteer` is `kLoop` at the corresponding time. -/
theorem ksteer_steerSystemOf (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout)
    (m : ℕ) (lam t' τ : ℝ) :
    (steerSystemOf P N1 k S m lam t').ksteer τ = kLoop P N1 k S m (steerTime P N1 k S m τ) := by
  change coefC2 P N1 k S m (steerTime P N1 k S m τ) * chiOne S m /
      chi S m (steerTime P N1 k S m τ) ^ 2 + coefD4 P N1 k S m (steerTime P N1 k S m τ) = _
  unfold coefD4
  ring

/-- The model equation M4: `logP' = ksteer v`. -/
theorem eqM4_steerSystemOf {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ}
    {lam t' : ℝ} (hΓ : 0 < S.Gam P N1 k m) (hN : N P N1 m ≠ 0) (hχ₁ : chiOne S m ≠ 0)
    (hΘ : ∀ t ∈ Ioo (S.tOne m) t', HasDerivAt (S.Theta m) (S.acoef P N1 k m t * S.Omega m t) t)
    (hneg : ∀ t ∈ Ioo (S.tOne m) t', S.Theta m t < 0) :
    ∀ τ ∈ Ioo 0 (steerSystemOf P N1 k S m lam t').tauEnd,
      HasDerivAt (steerSystemOf P N1 k S m lam t').logP
        ((steerSystemOf P N1 k S m lam t').ksteer τ * (steerSystemOf P N1 k S m lam t').v τ)
        τ := by
  intro τ hτ
  have ht : steerTime P N1 k S m τ ∈ Ioo (S.tOne m) t' := RecoverS.timeOf_mem_Ioo hΓ hτ
  have hlog := hasDerivAt_log_negAmp (hΘ _ ht) (hneg _ ht)
  have h := RecoverS.hasDerivAt_rescale (f := fun s ↦ Real.log (-S.Theta m s)) (t₁ := S.tOne m)
    (Γ := S.Gam P N1 k m) (τ := τ) hlog
  rw [ksteer_steerSystemOf]
  change HasDerivAt (fun σ' ↦ Real.log (S.Pamp m (steerTime P N1 k S m σ')))
    (kLoop P N1 k S m (steerTime P N1 k S m τ) * vsh P N1 S m (steerTime P N1 k S m τ)) τ
  unfold kLoop vsh SkeletonReadout.slope SkeletonReadout.Pamp
  rw [ktilde_mul_vsh (sigma_ne_zero_and_sinTilt_ne_zero hΓ.ne').1 hN hχ₁]
  exact h.congr_deriv (by unfold steerTime; ring)

/-- With `Theta_m` continuous and negative on the steer, the model `logP` is continuous. -/
private theorem logP_cont_steerSystemOf {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} {m : ℕ} {lam t' : ℝ} (hΓ : 0 < S.Gam P N1 k m)
    (hΘc : ContinuousOn (S.Theta m) (Icc (S.tOne m) t'))
    (hneg : ∀ t ∈ Icc (S.tOne m) t', S.Theta m t < 0) :
    ContinuousOn (steerSystemOf P N1 k S m lam t').logP
      (Icc 0 (steerSystemOf P N1 k S m lam t').tauEnd) := by
  change ContinuousOn (fun σ' ↦ Real.log (S.Pamp m (steerTime P N1 k S m σ')))
    (Icc 0 (S.Gam P N1 k m * (t' - S.tOne m)))
  unfold SkeletonReadout.Pamp steerTime
  have h := RecoverS.continuousOn_rescale hΓ hΘc
  refine (h.neg).log ?_
  intro σ' hσ'
  have := hneg _ (RecoverS.timeOf_mem_Icc hΓ hσ')
  change -S.Theta m (S.tOne m + σ' / S.Gam P N1 k m) ≠ 0
  linarith

/-- A function continuous on `[tOne, t']` stays continuous in model time. -/
theorem continuousOn_steerTime {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout}
    {m : ℕ} {t' : ℝ} {f : ℝ → ℝ} (hΓ : 0 < S.Gam P N1 k m)
    (hf : ContinuousOn f (Icc (S.tOne m) t')) :
    ContinuousOn (fun τ ↦ f (steerTime P N1 k S m τ)) (Icc 0 (S.Gam P N1 k m * (t' - S.tOne m))) :=
  RecoverS.continuousOn_rescale hΓ hf

/-- Continuity of the model data on the model interval, from continuity of `χ`, `W`, `vsh`,
`log Pamp` and the coefficients on the steer. -/
private theorem continuity_steerSystemOf {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} {m : ℕ} {lam t' : ℝ} (hΓ : 0 < S.Gam P N1 k m)
    (hchi : ContinuousOn (chi S m) (Icc (S.tOne m) t'))
    (hW : ContinuousOn (Wsh S m) (Icc (S.tOne m) t'))
    (hv : ContinuousOn (vsh P N1 S m) (Icc (S.tOne m) t'))
    (hlogP : ContinuousOn (fun t ↦ Real.log (S.Pamp m t)) (Icc (S.tOne m) t'))
    (hc1 : ContinuousOn (coefC1 P N1 k S m) (Icc (S.tOne m) t'))
    (hd1 : ContinuousOn (coefD1 P N1 k S m) (Icc (S.tOne m) t'))
    (hc2 : ContinuousOn (coefC2 P N1 k S m) (Icc (S.tOne m) t'))
    (hc3 : ContinuousOn (coefC3 P N1 k S m) (Icc (S.tOne m) t'))
    (hd2 : ContinuousOn (coefD2 P N1 k S m lam) (Icc (S.tOne m) t'))
    (hd3 : ContinuousOn (coefD3 S m) (Icc (S.tOne m) t'))
    (hd4 : ContinuousOn (coefD4 P N1 k S m) (Icc (S.tOne m) t')) :
    ContinuousOn (steerSystemOf P N1 k S m lam t').chi
        (Icc 0 (steerSystemOf P N1 k S m lam t').tauEnd) ∧
      ContinuousOn (steerSystemOf P N1 k S m lam t').W
        (Icc 0 (steerSystemOf P N1 k S m lam t').tauEnd) ∧
      ContinuousOn (steerSystemOf P N1 k S m lam t').v
        (Icc 0 (steerSystemOf P N1 k S m lam t').tauEnd) ∧
      ContinuousOn (steerSystemOf P N1 k S m lam t').logP
        (Icc 0 (steerSystemOf P N1 k S m lam t').tauEnd) ∧
      (ContinuousOn (steerSystemOf P N1 k S m lam t').c1
          (Icc 0 (steerSystemOf P N1 k S m lam t').tauEnd) ∧
        ContinuousOn (steerSystemOf P N1 k S m lam t').d1
          (Icc 0 (steerSystemOf P N1 k S m lam t').tauEnd)) ∧
      (ContinuousOn (steerSystemOf P N1 k S m lam t').c2
          (Icc 0 (steerSystemOf P N1 k S m lam t').tauEnd) ∧
        ContinuousOn (steerSystemOf P N1 k S m lam t').c3
          (Icc 0 (steerSystemOf P N1 k S m lam t').tauEnd) ∧
        ContinuousOn (steerSystemOf P N1 k S m lam t').d2
          (Icc 0 (steerSystemOf P N1 k S m lam t').tauEnd) ∧
        ContinuousOn (steerSystemOf P N1 k S m lam t').d3
          (Icc 0 (steerSystemOf P N1 k S m lam t').tauEnd)) ∧
      ContinuousOn (steerSystemOf P N1 k S m lam t').d4
        (Icc 0 (steerSystemOf P N1 k S m lam t').tauEnd) :=
  ⟨continuousOn_steerTime hΓ hchi, continuousOn_steerTime hΓ hW, continuousOn_steerTime hΓ hv,
    continuousOn_steerTime hΓ hlogP,
    ⟨continuousOn_steerTime hΓ hc1, continuousOn_steerTime hΓ hd1⟩,
    ⟨continuousOn_steerTime hΓ hc2, continuousOn_steerTime hΓ hc3, continuousOn_steerTime hΓ hd2,
      continuousOn_steerTime hΓ hd3⟩,
    continuousOn_steerTime hΓ hd4⟩

/-- Under the steer bootstrap band `bootBS`, the model stays in its envelope `χ/χ₁ ∈ [1/2, 2]`,
`W ∈ [-1, 2 + cLam]`. -/
theorem steerEnvelope_steerSystemOf {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout}
    {m : ℕ} {lam t' : ℝ} (hΓ : 0 < S.Gam P N1 k m) (hχ₁ : 0 < chiOne S m)
    (hBS : bootBS P S m t') :
    (steerSystemOf P N1 k S m lam t').SteerEnvelope P.cLam := by
  intro τ hτ
  have ht : steerTime P N1 k S m τ ∈ Icc (S.tOne m) t' := RecoverS.timeOf_mem_Icc hΓ hτ
  obtain ⟨h1, h2, h3, h4⟩ := hBS _ ht
  change 1 / 2 ≤ chi S m (steerTime P N1 k S m τ) / chiOne S m ∧
    chi S m (steerTime P N1 k S m τ) / chiOne S m ≤ 2 ∧
    -1 ≤ Wsh S m (steerTime P N1 k S m τ) ∧ Wsh S m (steerTime P N1 k S m τ) ≤ 2 + P.cLam
  refine ⟨?_, ?_, h3, h4⟩
  · rw [le_div_iff₀ hχ₁]; linarith
  · rw [div_le_iff₀ hχ₁]; linarith

/-- The starting data of the model at size `δ`: `chiOne`, `W(tOne)` and `vsh(tOne)` within `a`, `b`,
`c` of their model values with `a, b, c ≤ δ`, `1/Lam ≤ δ`, a nonnegative normalized kick and the
steer of full length. -/
theorem steerData_steerSystemOf {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout}
    {m : ℕ} {lam t' δ a b c : ℝ} (hΓ : 0 < S.Gam P N1 k m)
    (hχ₁ : (Window.relTol a).Mem (chiOne S m)) (hW0 : |Wsh S m (S.tOne m)| ≤ b)
    (hv0 : (Window.relTol c).Mem (vsh P N1 S m (S.tOne m)))
    (ha : a ≤ δ) (hb : b ≤ δ) (hc : c ≤ δ)
    (hL : 0 < SkeletonReadout.Lam P N1 k m) (hLδ : (SkeletonReadout.Lam P N1 k m)⁻¹ ≤ δ)
    (hμ : 0 ≤ muSteer P N1 k S m lam)
    (ht1 : S.tOne m ≤ t') (ht2 : t' ≤ S.tB m)
    (htB : S.tB m = S.tOne m + (1 + (SkeletonReadout.Lam P N1 k m)⁻¹) / S.Gam P N1 k m) :
    (steerSystemOf P N1 k S m lam t').SteerData δ := by
  obtain ⟨hχlo, hχhi⟩ := hχ₁
  obtain ⟨hvlo, hvhi⟩ := hv0
  simp only [Window.relTol] at hχlo hχhi hvlo hvhi
  refine ⟨?_, ?_, ?_, ?_, hL, hLδ, hμ, ?_, ?_⟩
  · change chi S m (steerTime P N1 k S m 0) = chiOne S m
    simp [steerTime, chi, chiOne]
  · change |chiOne S m - 1| ≤ δ
    rw [abs_le]; constructor <;> linarith
  · change |Wsh S m (steerTime P N1 k S m 0)| ≤ δ
    have : steerTime P N1 k S m 0 = S.tOne m := by simp [steerTime]
    rw [this]; exact hW0.trans hb
  · change |vsh P N1 S m (steerTime P N1 k S m 0) - 1| ≤ δ
    have : steerTime P N1 k S m 0 = S.tOne m := by simp [steerTime]
    rw [this, abs_le]; constructor <;> linarith
  · change 0 ≤ S.Gam P N1 k m * (t' - S.tOne m)
    exact mul_nonneg hΓ.le (by linarith)
  · change S.Gam P N1 k m * (t' - S.tOne m) ≤ 1 + (SkeletonReadout.Lam P N1 k m)⁻¹
    have h : S.Gam P N1 k m * (t' - S.tOne m) ≤ S.Gam P N1 k m * (S.tB m - S.tOne m) :=
      mul_le_mul_of_nonneg_left (by linarith) hΓ.le
    have h' : S.Gam P N1 k m * (S.tB m - S.tOne m) = 1 + (SkeletonReadout.Lam P N1 k m)⁻¹ := by cas
    linarith

/-- If `κ ∈ [(1 - a) κ₀, κ₀]` with `a ≤ 1/2`, then `|κ₀ / κ - 1| ≤ 2a`. -/
private theorem coefC3_box_of_kappa {κ κ₀ a : ℝ} (hκ₀ : 0 < κ₀) (hlo : (1 - a) * κ₀ ≤ κ)
    (hhi : κ ≤ κ₀) (ha : a ≤ 1 / 2) : |κ₀ / κ - 1| ≤ 2 * a := by
  have hκpos : 0 < κ := by nlinarith
  rw [abs_le]
  constructor
  · rw [le_sub_iff_add_le, le_div_iff₀ hκpos]; nlinarith
  · rw [sub_le_iff_le_add, div_le_iff₀ hκpos]; nlinarith

/-- If `κ ∈ [(1 - a) κ₀, κ₀]`, then `|κ / κ₀ - 1| ≤ a`. -/
private theorem kappaRatio_box {κ κ₀ a : ℝ} (hκ₀ : 0 < κ₀) (hlo : (1 - a) * κ₀ ≤ κ) (hhi : κ ≤ κ₀) :
    |κ / κ₀ - 1| ≤ a := by
  rw [abs_le]
  constructor
  · rw [le_sub_iff_add_le, le_div_iff₀ hκ₀]; nlinarith
  · rw [sub_le_iff_le_add, div_le_iff₀ hκ₀]; nlinarith

/-- From windows on `kappa`, `epsA` and the tilt gap `ϑ`, the model coefficients satisfy
`|c1 - 1| ≤ a + θ^2/2 + a θ^2/2`, `|c2 - 1| ≤ a' + a + a' a` and `|c3 - 1| ≤ 2a`. -/
theorem coefBoxes_c123 {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ}
    {t a a' θ : ℝ} (hκ₀ : 0 < sinTilt P N1 k S m)
    (hκlo : (1 - a) * sinTilt P N1 k S m ≤ kappa S m t) (hκhi : kappa S m t ≤ sinTilt P N1 k S m)
    (ha : a ≤ 1 / 2) (hεA : |epsA P N1 S m t| ≤ a')
    (hϑ : |S.vartheta m t| ≤ θ) :
    |coefC1 P N1 k S m t - 1| ≤ a + θ ^ 2 / 2 + a * (θ ^ 2 / 2) ∧
      |coefC2 P N1 k S m t - 1| ≤ a' + a + a' * a ∧ |coefC3 P N1 k S m t - 1| ≤ 2 * a := by
  have hr := kappaRatio_box hκ₀ hκlo hκhi
  have hcos : |Real.cos (S.vartheta m t) - 1| ≤ θ ^ 2 / 2 := by
    refine (Analysis.abs_cos_sub_one_le_sq_div_two _).trans ?_
    have := sq_abs (S.vartheta m t)
    have hθ0 : 0 ≤ θ := (abs_nonneg _).trans hϑ
    nlinarith [abs_nonneg (S.vartheta m t)]
  refine ⟨?_, ?_, ?_⟩
  · unfold coefC1
    exact SteerBoxesState.mul_sub_one_abs_le hr hcos
  · unfold coefC2
    rw [mul_div_assoc]
    exact SteerBoxesState.mul_sub_one_abs_le (by simpa using hεA) hr
  · unfold coefC3
    exact coefC3_box_of_kappa hκ₀ hκlo hκhi ha

/-- If `|q - 1| ≤ a ≤ 1/2`, then `|1/q - 1| ≤ 2a`. -/
private theorem abs_inv_sub_one_le {q a : ℝ} (hq : |q - 1| ≤ a) (ha : a ≤ 1 / 2) :
    |q⁻¹ - 1| ≤ 2 * a := by
  obtain ⟨h1, h2⟩ := abs_le.1 hq
  have hqpos : 0 < q := by linarith
  have h : q⁻¹ - 1 = (1 - q) / q := by field_simp
  rw [h, abs_div, abs_of_pos hqpos, div_le_iff₀ hqpos]
  rw [abs_sub_comm] at hq
  nlinarith [hq, abs_nonneg (q - 1)]

/-- From a window on `kappa` and `|e4| ≤ a''`, `|c4 - 1| ≤ a + a'' + a a''` and a matching bound on
`d3`. -/
theorem coefBoxes_c4_d3 {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ}
    {t a a'' : ℝ} (hκ₀ : 0 < sinTilt P N1 k S m)
    (hκ1lo : (1 - a) * sinTilt P N1 k S m ≤ kappa S m (S.tOne m))
    (hκ1hi : kappa S m (S.tOne m) ≤ sinTilt P N1 k S m)
    (hκlo : (1 - a) * sinTilt P N1 k S m ≤ kappa S m t) (hκhi : kappa S m t ≤ sinTilt P N1 k S m)
    (ha : a ≤ 1 / 2) (he : |e4 S m| ≤ a'') :
    |coefC4 P N1 k S m - 1| ≤ a + a'' + a * a'' ∧
      |coefD3 S m t| ≤ (a + 2 * a + a * (2 * a)) + a'' + (a + 2 * a + a * (2 * a)) * a'' := by
  have hr1 := kappaRatio_box hκ₀ hκ1lo hκ1hi
  have hr := kappaRatio_box hκ₀ hκlo hκhi
  have he' : |1 + e4 S m - 1| ≤ a'' := by simpa using he
  refine ⟨?_, ?_⟩
  · unfold coefC4
    exact SteerBoxesState.mul_sub_one_abs_le hr1 he'
  · have hκpos : 0 < kappa S m t := by nlinarith
    have hinv := abs_inv_sub_one_le hr ha
    have hratio : |kappa S m (S.tOne m) / sinTilt P N1 k S m * (kappa S m t / sinTilt P N1 k S m)⁻¹
        - 1| ≤ a + 2 * a + a * (2 * a) := SteerBoxesState.mul_sub_one_abs_le hr1 hinv
    have heq : kappa S m (S.tOne m) / sinTilt P N1 k S m * (kappa S m t / sinTilt P N1 k S m)⁻¹ =
        kappa S m (S.tOne m) / kappa S m t := by grind
    rw [heq] at hratio
    have h := SteerBoxesState.mul_sub_one_abs_le hratio he'
    unfold coefD3
    rw [abs_sub_comm]
    exact h

/-- If `χ ≤ χhi` and `|E2| ≤ E2hi`, then `|d1| ≤ χhi E2hi / Γ`. -/
theorem coefD1_box {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ}
    {t χhi E2hi : ℝ} (hΓ : 0 < S.Gam P N1 k m) (hχ : chi S m t ≤ χhi)
    (hE : |S.E2 m t| ≤ E2hi) :
    |coefD1 P N1 k S m t| ≤ χhi * E2hi / S.Gam P N1 k m := by
  have hχ0 : 0 ≤ chi S m t := norm_nonneg _
  unfold coefD1
  rw [abs_div, abs_mul, abs_of_nonneg hχ0, abs_of_pos hΓ]
  exact div_le_div_of_nonneg_right (mul_le_mul hχ hE (abs_nonneg _) (hχ0.trans hχ)) hΓ.le

/-- A bound on the remainder `d2` from `|epsA| ≤ a'`, the horizontal component, the top tilt, the
tilt gap and a floor `χlo` on the top length. -/
theorem coefD2_box {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ}
    {lam t a' Zhi φhi θ χlo : ℝ} (hκ₀ : 0 < sinTilt P N1 k S m) (hεA : |epsA P N1 S m t| ≤ a')
    (hκ0 : 0 ≤ kappa S m t) (hκ : kappa S m t ≤ sinTilt P N1 k S m)
    (hZ : |S.ZsteerAt P N1 k m lam t| ≤ Zhi) (hφ : |S.phi m t| ≤ φhi) (hϑ : |S.vartheta m t| ≤ θ)
    (hχlo : 0 < χlo) (hχ : χlo ≤ chi S m t) :
    |coefD2 P N1 k S m lam t| ≤
      (1 + a') * (sinTilt P N1 k S m * (φhi ^ 2 / 2) + Zhi * (θ ^ 2 / 2)) /
        (sinTilt P N1 k S m * χlo) := by
  have hχpos : 0 < chi S m t := hχlo.trans_le hχ
  have hden : 0 < sinTilt P N1 k S m * chi S m t := mul_pos hκ₀ hχpos
  have h1 : |1 + epsA P N1 S m t| ≤ 1 + a' := by grind
  have hcosφ : |Real.cos (S.phi m t) - 1| ≤ φhi ^ 2 / 2 := by
    refine (Analysis.abs_cos_sub_one_le_sq_div_two _).trans ?_
    have := sq_abs (S.phi m t)
    nlinarith [abs_nonneg (S.phi m t), (abs_nonneg _).trans hφ]
  have hcosϑ : |Real.cos (S.vartheta m t) - 1| ≤ θ ^ 2 / 2 := by
    refine (Analysis.abs_cos_sub_one_le_sq_div_two _).trans ?_
    have := sq_abs (S.vartheta m t)
    nlinarith [abs_nonneg (S.vartheta m t), (abs_nonneg _).trans hϑ]
  have hnum : |kappa S m t * (Real.cos (S.phi m t) - 1) -
      S.ZsteerAt P N1 k m lam t * (Real.cos (S.vartheta m t) - 1)| ≤
      sinTilt P N1 k S m * (φhi ^ 2 / 2) + Zhi * (θ ^ 2 / 2) := by
    have ha := abs_sub_le (kappa S m t * (Real.cos (S.phi m t) - 1)) 0
      (S.ZsteerAt P N1 k m lam t * (Real.cos (S.vartheta m t) - 1))
    simp only [sub_zero, zero_sub, abs_neg, abs_mul] at ha
    have hb : |kappa S m t| * |Real.cos (S.phi m t) - 1| ≤ sinTilt P N1 k S m * (φhi ^ 2 / 2) := by
      rw [abs_of_nonneg hκ0]
      exact mul_le_mul hκ hcosφ (abs_nonneg _) (hκ0.trans hκ)
    have hc : |S.ZsteerAt P N1 k m lam t| * |Real.cos (S.vartheta m t) - 1| ≤ Zhi * (θ ^ 2 / 2) :=
      mul_le_mul hZ hcosϑ (abs_nonneg _) ((abs_nonneg _).trans hZ)
    linarith
  have hnn : 0 ≤ sinTilt P N1 k S m * (φhi ^ 2 / 2) + Zhi * (θ ^ 2 / 2) := by grind
  unfold coefD2
  rw [abs_div, abs_mul, abs_of_pos hden]
  have hprod : |1 + epsA P N1 S m t| *
      |kappa S m t * (Real.cos (S.phi m t) - 1) -
        S.ZsteerAt P N1 k m lam t * (Real.cos (S.vartheta m t) - 1)| ≤
      (1 + a') * (sinTilt P N1 k S m * (φhi ^ 2 / 2) + Zhi * (θ ^ 2 / 2)) :=
    mul_le_mul h1 hnum (abs_nonneg _) (by linarith [abs_nonneg (1 + epsA P N1 S m t)])
  calc _ ≤ (1 + a') * (sinTilt P N1 k S m * (φhi ^ 2 / 2) + Zhi * (θ ^ 2 / 2)) /
        (sinTilt P N1 k S m * chi S m t) := div_le_div_of_nonneg_right hprod hden.le
    _ ≤ _ := by
        apply div_le_div_of_nonneg_left _ (mul_pos hκ₀ hχlo) (mul_le_mul_of_nonneg_left hχ hκ₀.le)
        have : 0 ≤ 1 + a' := by linarith [(abs_nonneg _).trans hεA]
        positivity

/-- The old part of `calG`: the sum over the layers `i < m - 1` of
`ramp_i Aamp_i sin(thetaPair i m)`. -/
@[expose]
def calGold (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ) (t : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (m - 1), S.ramp P N1 k i t * S.Aamp P N1 i t * Real.sin (S.thetaPair i m t)

/-- The model error `d4` is `calGold chiOne / (χ σ_{m-1} Γ)`. -/
theorem coefD4_eq {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ} {t : ℝ}
    (hm : 1 ≤ m) (hN : N P N1 m ≠ 0) (hχ : chi S m t ≠ 0) (hσ : S.sigma (m - 1) ≠ 0)
    (hκ₀ : sinTilt P N1 k S m ≠ 0)
    (hacoef : S.acoef P N1 k m t = S.calG P N1 k m t / (N P N1 m * ‖S.zeta m t‖))
    (hramp : S.ramp P N1 k (m - 1) t = 1) :
    coefD4 P N1 k S m t =
      calGold P N1 k S m t * chiOne S m / (chi S m t * S.sigma (m - 1) * S.Gam P N1 k m) := by
  have hsplit : S.calG P N1 k m t = calGold P N1 k S m t +
      S.ramp P N1 k (m - 1) t * S.Aamp P N1 (m - 1) t * Real.sin (S.thetaPair (m - 1) m t) := by
    unfold SkeletonReadout.calG calGold
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    rw [Finset.sum_range_succ]
    simp
  have hζ : ‖S.zeta m t‖ = chi S m t := rfl
  have hθ : S.thetaPair (m - 1) m t = S.vartheta m t := rfl
  have hrho : Real.exp (S.rho m t) = chi S m t := by
    unfold SkeletonReadout.rho chi; exact Real.exp_log (norm_pos_iff.2 (norm_ne_zero_iff.1 hχ))
  unfold coefD4 kLoop coefC2 epsA kappa
  rw [hacoef, hsplit, hramp, hθ, hrho, hζ, Gam_eq_sigma_mul_sinTilt P N1 k S m]
  field_simp
  ring

/-- If `|calGold| ≤ Gold`, then `|d4| ≤ Gold chiOne / (χ σ_{m-1} Γ)`. -/
theorem coefD4_box {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ}
    {t Gold : ℝ} (hm : 1 ≤ m) (hN : N P N1 m ≠ 0) (hχ : 0 < chi S m t) (hσ : 0 < S.sigma (m - 1))
    (hκ₀ : 0 < sinTilt P N1 k S m) (hχ₁ : 0 ≤ chiOne S m)
    (hacoef : S.acoef P N1 k m t = S.calG P N1 k m t / (N P N1 m * ‖S.zeta m t‖))
    (hramp : S.ramp P N1 k (m - 1) t = 1) (hG : |calGold P N1 k S m t| ≤ Gold) :
    |coefD4 P N1 k S m t| ≤ Gold * chiOne S m / (chi S m t * S.sigma (m - 1) * S.Gam P N1 k m) := by
  have hGam : 0 < S.Gam P N1 k m := by rw [Gam_eq_sigma_mul_sinTilt]; exact mul_pos hσ hκ₀
  have hden : 0 < chi S m t * S.sigma (m - 1) * S.Gam P N1 k m := by positivity
  rw [coefD4_eq hm hN hχ.ne' hσ.ne' hκ₀.ne' hacoef hramp, abs_div, abs_of_pos hden, abs_mul,
    abs_of_nonneg hχ₁]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hG hχ₁) hden.le

/-- Under (H) at stage `m`, `tIn n + 1/Γ_n ≤ tIn m` for every earlier stage `1 ≤ n < m`. -/
private theorem tIn_add_inv_Gam_le {C : HypConsts} {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} {m : ℕ} (hH : HypH C P N1 k S m) {n : ℕ} (hn1 : 1 ≤ n)
    (hnm : n < m) : S.tIn n + (S.Gam P N1 k n)⁻¹ ≤ S.tIn m := by
  have hchain : ∀ d : ℕ, ∀ n : ℕ, 1 ≤ n → n + d < m → S.tIn (n + 1) ≤ S.tIn (n + d + 1) := by
    intro d
    induction d with
    | zero => intro n _ _; simp
    | succ d ih =>
      intro n hn1 hnd
      have h1 := ih n hn1 (by omega)
      obtain ⟨ha, hb, hc, hd⟩ := hH.times (n + d + 1) (by omega) (by omega)
      have : S.tIn (n + d + 1) ≤ S.tIn (n + d + 1 + 1) := by rw [← hd]; linarith
      calc S.tIn (n + 1) ≤ S.tIn (n + d + 1) := h1
        _ ≤ S.tIn (n + (d + 1) + 1) := by simpa [add_assoc, add_comm, add_left_comm] using this
  obtain ⟨_, hb, hc, hd⟩ := hH.times n hn1 hnm
  have hramp := (hH.ramp_done n hn1 hnm).2
  have hstep : S.tIn n + (S.Gam P N1 k n)⁻¹ ≤ S.tIn (n + 1) := by rw [← hd]; linarith
  obtain ⟨d, rfl⟩ : ∃ d, m = n + d + 1 := ⟨m - n - 1, by omega⟩
  exact hstep.trans (hchain d n hn1 (by omega))

/-- Under (H) at stage `m`, with `eta = 1` from `1` on, every older ramp equals `1` from `tIn m`
on. -/
theorem ramp_eq_one_of_hypH {C : HypConsts} {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} {m : ℕ} (hH : HypH C P N1 k S m)
    (hη : ∀ s : ℝ, 1 ≤ s → P.eta s = 1) {t : ℝ} (ht : S.tIn m ≤ t) :
    ∀ n ∈ Finset.Ico 1 m, S.ramp P N1 k n t = 1 := by
  intro n hn
  obtain ⟨hn1, hnm⟩ := Finset.mem_Ico.1 hn
  have hn0 : n ≠ 0 := by omega
  have hΓ := (hH.ramp_done n hn1 hnm).1
  have hle := tIn_add_inv_Gam_le hH hn1 hnm
  have h1 : 1 ≤ S.Gam P N1 k n * (t - S.tIn n) := by
    have : (S.Gam P N1 k n)⁻¹ ≤ t - S.tIn n := by linarith
    have := mul_le_mul_of_nonneg_left this hΓ.le
    rwa [mul_inv_cancel₀ hΓ.ne'] at this
  simp only [SkeletonReadout.ramp, hn0, ite_false]
  exact hη _ h1

/-- The read-off model solves all its reduced equations M1 to M4, given continuity of the model data
and coefficients on the steer, the laws of motion of the top flow map and of the top and previous
amplitudes, covectors in polar form, nonzero `ζ_m` and `kappa`, negative `Theta_m`, the older ramps
at `1` and the steer prescription for `ζ_0`. -/
theorem reducedEqs_steerSystemOf {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout}
    {m : ℕ} {lam t' : ℝ} (hm : 2 ≤ m) (hΓ : 0 < S.Gam P N1 k m) (hN : N P N1 m ≠ 0)
    (hχ₁ : chiOne S m ≠ 0) (hΛ : 0 < SkeletonReadout.Lam P N1 k m) (hη : ∀ s ≥ 1, P.eta s = 1)
    (hη₂ : ∀ y ≤ 0, P.eta2 y = 0) (hκ1 : kappa S m (S.tOne m) ≠ 0)
    (hchi : ContinuousOn (chi S m) (Icc (S.tOne m) t'))
    (hW : ContinuousOn (Wsh S m) (Icc (S.tOne m) t'))
    (hv : ContinuousOn (vsh P N1 S m) (Icc (S.tOne m) t'))
    (hΘc : ContinuousOn (S.Theta m) (Icc (S.tOne m) t'))
    (hnegc : ∀ t ∈ Icc (S.tOne m) t', S.Theta m t < 0)
    (hc1 : ContinuousOn (coefC1 P N1 k S m) (Icc (S.tOne m) t'))
    (hd1 : ContinuousOn (coefD1 P N1 k S m) (Icc (S.tOne m) t'))
    (hc2 : ContinuousOn (coefC2 P N1 k S m) (Icc (S.tOne m) t'))
    (hc3 : ContinuousOn (coefC3 P N1 k S m) (Icc (S.tOne m) t'))
    (hd2 : ContinuousOn (coefD2 P N1 k S m lam) (Icc (S.tOne m) t'))
    (hd3 : ContinuousOn (coefD3 S m) (Icc (S.tOne m) t'))
    (hd4 : ContinuousOn (coefD4 P N1 k S m) (Icc (S.tOne m) t'))
    (hcoh : ∀ s, S.zeta m s = Mat2.cotrans (S.M m s) (S.p m))
    (hM : ∀ t ∈ Ioo (S.tOne m) t',
      HasDerivAt (S.M m) ((S.Dbelow P N1 k m t).comp (S.M m t)) t)
    (hdet : ∀ t ∈ Ioo (S.tOne m) t', Mat2.det (S.M m t) ≠ 0)
    (hΘ : ∀ t ∈ Ioo (S.tOne m) t', HasDerivAt (S.Theta m) (S.acoef P N1 k m t * S.Omega m t) t)
    (hΩ : ∀ t ∈ Ioo (S.tOne m) t', HasDerivAt (S.Omega m) (S.bcoef P N1 m t * S.Theta m t) t)
    (hΩp : ∀ t ∈ Ioo (S.tOne m) t',
      HasDerivAt (S.Omega (m - 1)) (S.bcoef P N1 (m - 1) t * S.Theta (m - 1) t) t)
    (htiltp : ∀ t ∈ Ioo (S.tOne m) t',
      S.zeta (m - 1) t = ‖S.zeta (m - 1) t‖ • Mat2.unitAt (S.phi (m - 1) t))
    (htilt : ∀ t ∈ Ioo (S.tOne m) t', S.zeta m t = ‖S.zeta m t‖ • Mat2.unitAt (S.phi m t))
    (hsteer : ∀ t ∈ Ioo (S.tOne m) t', (S.zeta m t) 0 = S.ZsteerAt P N1 k m lam t)
    (hramp : ∀ t ∈ Ioo (S.tOne m) t', ∀ i ∈ Finset.Ico 1 m, S.ramp P N1 k i t = 1)
    (hζ : ∀ t ∈ Ioo (S.tOne m) t', S.zeta m t ≠ 0)
    (hκ : ∀ t ∈ Ioo (S.tOne m) t', kappa S m t ≠ 0) :
    (steerSystemOf P N1 k S m lam t').ReducedEqs ⟨P.eta, P.eta2⟩ := by
  have hΘne : ∀ t ∈ Ioo (S.tOne m) t', S.Theta m t ≠ 0 :=
    fun t ht ↦ (hnegc t (Ioo_subset_Icc_self ht)).ne
  have hneg : ∀ t ∈ Ioo (S.tOne m) t', S.Theta m t < 0 :=
    fun t ht ↦ hnegc t (Ioo_subset_Icc_self ht)
  have hlogP : ContinuousOn (fun t ↦ Real.log (S.Pamp m t)) (Icc (S.tOne m) t') :=
    hΘc.neg.log fun t ht ↦ (neg_pos.2 (hnegc t ht)).ne'
  obtain ⟨cchi, cW, cv, -, cc1, cc2, cd4⟩ := continuity_steerSystemOf (lam := lam) hΓ hchi hW hv
    hlogP hc1 hd1 hc2 hc3 hd2 hd3 hd4
  exact
    { chi_cont := cchi
      W_cont := cW
      v_cont := cv
      logP_cont := logP_cont_steerSystemOf hΓ hΘc hnegc
      c1_cont := cc1
      c2_cont := cc2
      d4_cont := cd4
      eqM1 := eqM1_steerSystemOf hm hΓ hcoh hM hdet hζ htilt hramp
      eqM2a := eqM2a_steerSystemOf hm hΓ hΛ.le hη₂ hκ1 hΩp htiltp htilt hsteer hζ hκ
      eqM2b := eqM2b_steerSystemOf hm hΓ hΛ.ne' hη hΩp htiltp htilt hsteer hζ hκ
      eqM3a := eqM3a_steerSystemOf hΓ hN hχ₁ hΛ.le hη₂ hκ1 hΘ hΩ hΘne hsteer hζ
      eqM3b := eqM3b_steerSystemOf hΓ hN hχ₁ hΛ.ne' hη hΘ hΩ hΘne hsteer hζ
      eqM4 := eqM4_steerSystemOf hΓ hN hχ₁ hΘ hneg }

/-- The readout tilt is continuous where the angle and the polar angle are. -/
private theorem continuousOn_tilt_readout {S : SkeletonReadout} {I : Set ℝ} {j : ℕ}
    (hψ : ContinuousOn S.psi I)
    (hφ : ContinuousOn (S.phi j) I) : ContinuousOn (S.tilt j) I := by
  by_cases hj : j = 0
  · have : S.tilt j = fun t ↦ -S.psi t := funext fun t ↦ by simp [SkeletonReadout.tilt, hj]
    rw [this]; exact hψ.neg
  · have : S.tilt j = S.phi j := funext fun t ↦ by simp [SkeletonReadout.tilt, hj]
    rw [this]; exact hφ

/-- `φ ↦ unitAt φ` is continuous. -/
private theorem continuous_unitAt : Continuous fun φ : ℝ ↦ Mat2.unitAt φ := by fun_prop

/-- Continuity of `χ`, `W`, the model coefficients and `a` on a set where the readout is continuous,
the profiles are continuous, and `ζ_m` and `kappa` do not vanish. -/
theorem continuousOn_coefficients {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout}
    {m : ℕ} {lam : ℝ} {I : Set ℝ} (hψ : ContinuousOn S.psi I)
    (hφ : ∀ j ≤ m, ContinuousOn (S.phi j) I) (hζ : ∀ j ≤ m, ContinuousOn (S.zeta j) I)
    (hΘ : ∀ j ≤ m, ContinuousOn (S.Theta j) I) (hΩ : ∀ j ≤ m, ContinuousOn (S.Omega j) I)
    (hη : Continuous P.eta) (hη₂ : Continuous P.eta2) (hN : N P N1 m ≠ 0)
    (hs : sinTilt P N1 k S m ≠ 0)
    (hζ0 : ∀ t ∈ I, S.zeta m t ≠ 0) (hκ0 : ∀ t ∈ I, kappa S m t ≠ 0) :
    ContinuousOn (chi S m) I ∧ ContinuousOn (Wsh S m) I ∧
    ContinuousOn (coefC1 P N1 k S m) I ∧ ContinuousOn (coefD1 P N1 k S m) I ∧
    ContinuousOn (coefC2 P N1 k S m) I ∧ ContinuousOn (coefC3 P N1 k S m) I ∧
    ContinuousOn (coefD2 P N1 k S m lam) I ∧ ContinuousOn (coefD3 S m) I ∧
    ContinuousOn (S.acoef P N1 k m) I := by
  have htilt : ∀ j ≤ m, ContinuousOn (S.tilt j) I :=
    fun j hj ↦ continuousOn_tilt_readout hψ (hφ j hj)
  have hvth : ContinuousOn (S.vartheta m) I := (htilt m le_rfl).sub (htilt (m - 1) (by omega))
  have hchi : ContinuousOn (chi S m) I := (hζ m le_rfl).norm
  have hrho : ContinuousOn (S.rho m) I :=
    hchi.log fun t ht ↦ norm_ne_zero_iff.2 (hζ0 t ht)
  have hκ : ContinuousOn (kappa S m) I :=
    hrho.rexp.mul (Real.continuous_sin.comp_continuousOn hvth)
  have hpair : ∀ i ≤ m, ContinuousOn (S.thetaPair i m) I :=
    fun i hi ↦ (htilt m le_rfl).sub (htilt i hi)
  have hE2 : ContinuousOn (S.E2 m) I := by
    unfold SkeletonReadout.E2
    refine continuousOn_finsetSum _ fun i hi ↦ ?_
    have him : i ≤ m := by have := (Finset.mem_Icc.1 hi).2; omega
    exact ((hΩ i him).mul (Real.continuous_sin.comp_continuousOn (hpair i him))).mul
      (Real.continuous_cos.comp_continuousOn (hpair i him))
  have hehat : ∀ j ≤ m, ContinuousOn (S.ehat j) I := by
    intro j hj
    by_cases hj0 : j = 0
    · have : S.ehat j = fun t ↦ Mat2.unitAt (-S.psi t) := funext fun t ↦ by
        simp [SkeletonReadout.ehat, hj0]
      rw [this]
      exact continuous_unitAt.comp_continuousOn hψ.neg
    · have : S.ehat j = fun t ↦ Mat2.unitAt (S.phi j t) := funext fun t ↦ by
        simp [SkeletonReadout.ehat, hj0]
      rw [this]
      exact continuous_unitAt.comp_continuousOn (hφ j hj)
  have hA : ∀ j ≤ m, ContinuousOn (S.Aamp P N1 j) I := by
    intro j hj
    by_cases hj0 : j = 0
    · have : S.Aamp P N1 j = fun _ ↦ P.A0 := funext fun t ↦ by simp [SkeletonReadout.Aamp, hj0]
      rw [this]; exact continuousOn_const
    · have : S.Aamp P N1 j = fun t ↦ N P N1 j * ‖S.zeta j t‖ * S.Pamp j t :=
        funext fun t ↦ by simp [SkeletonReadout.Aamp, hj0]
      rw [this]
      exact (continuousOn_const.mul (hζ j hj).norm).mul (hΘ j hj).neg
  have hramp : ∀ j ≤ m, ContinuousOn (S.ramp P N1 k j) I := by
    intro j _
    by_cases hj0 : j = 0
    · have : S.ramp P N1 k j = fun _ ↦ 1 := funext fun t ↦ by simp [SkeletonReadout.ramp, hj0]
      rw [this]; exact continuousOn_const
    · have : S.ramp P N1 k j = fun t ↦ P.eta (S.Gam P N1 k j * (t - S.tIn j)) :=
        funext fun t ↦ by simp [SkeletonReadout.ramp, hj0]
      rw [this]
      exact hη.comp_continuousOn ((continuousOn_const).mul (continuousOn_id.sub continuousOn_const))
  have hG : ContinuousOn (S.Gbelow P N1 k m) I := by
    unfold SkeletonReadout.Gbelow
    refine (continuousOn_finsetSum _ fun j hj ↦ ?_).neg
    have hjm : j ≤ m := (Finset.mem_range.1 hj).le
    exact ((hramp j hjm).mul (hA j hjm)).smul (hehat j hjm)
  have hperp : ContinuousOn (fun t ↦ Mat2.perp (S.zeta m t)) I :=
    FrameAlongRun.continuous_perp.comp_continuousOn (hζ m le_rfl)
  have hchi0 : ∀ t ∈ I, chi S m t ≠ 0 := fun t ht ↦ norm_ne_zero_iff.2 (hζ0 t ht)
  have ha : ContinuousOn (S.acoef P N1 k m) I := by
    have : S.acoef P N1 k m = fun t ↦ -(inner ℝ (Mat2.perp (S.zeta m t)) (S.Gbelow P N1 k m t)) /
        (N P N1 m * chi S m t ^ 2) := rfl
    rw [this]
    exact ((hperp.inner hG).neg).div (continuousOn_const.mul (hchi.pow 2)) fun t ht ↦
      mul_ne_zero hN (pow_ne_zero 2 (hchi0 t ht))
  have hepsA : ContinuousOn (epsA P N1 S m) I := by
    have : epsA P N1 S m = fun t ↦ S.Aamp P N1 (m - 1) t / S.sigma (m - 1) ^ 2 - 1 := rfl
    rw [this]
    exact ((hA (m - 1) (by omega)).div_const _).sub continuousOn_const
  have hZ : ContinuousOn (S.ZsteerAt P N1 k m lam) I := by
    have : S.ZsteerAt P N1 k m lam = fun t ↦
        (S.zeta m (S.tOne m)) 0 * (1 - P.eta (S.Gam P N1 k m * (t - S.tOne m))) -
          lam * ‖S.zeta m (S.tOne m)‖ *
            P.eta2 (SkeletonReadout.Lam P N1 k m * S.Gam P N1 k m *
              (t - S.tOne m - (S.Gam P N1 k m)⁻¹)) := rfl
    rw [this]
    apply Continuous.continuousOn
    fun_prop
  have hcosφ : ContinuousOn (fun t ↦ Real.cos (S.phi m t)) I :=
    Real.continuous_cos.comp_continuousOn (hφ m le_rfl)
  have hcosϑ : ContinuousOn (fun t ↦ Real.cos (S.vartheta m t)) I :=
    Real.continuous_cos.comp_continuousOn hvth
  refine ⟨hchi, (hΩ (m - 1) (by omega)).div_const _, ?_, ?_, ?_, ?_, ?_, ?_, ha⟩
  · have : coefC1 P N1 k S m = fun t ↦ kappa S m t / sinTilt P N1 k S m *
        Real.cos (S.vartheta m t) := rfl
    rw [this]; exact (hκ.div_const _).mul hcosϑ
  · have : coefD1 P N1 k S m = fun t ↦ chi S m t * S.E2 m t / S.Gam P N1 k m := rfl
    rw [this]; exact (hchi.mul hE2).div_const _
  · have : coefC2 P N1 k S m = fun t ↦ (1 + epsA P N1 S m t) * kappa S m t /
        sinTilt P N1 k S m := rfl
    rw [this]; exact ((continuousOn_const.add hepsA).mul hκ).div_const _
  · have : coefC3 P N1 k S m = fun t ↦ sinTilt P N1 k S m / kappa S m t := rfl
    rw [this]; exact continuousOn_const.div hκ hκ0
  · have : coefD2 P N1 k S m lam = fun t ↦ (1 + epsA P N1 S m t) *
        (kappa S m t * (Real.cos (S.phi m t) - 1) -
          S.ZsteerAt P N1 k m lam t * (Real.cos (S.vartheta m t) - 1)) /
        (sinTilt P N1 k S m * chi S m t) := rfl
    rw [this]
    exact ((continuousOn_const.add hepsA).mul ((hκ.mul (hcosφ.sub continuousOn_const)).sub
      (hZ.mul (hcosϑ.sub continuousOn_const)))).div (continuousOn_const.mul hchi)
      fun t ht ↦ mul_ne_zero hs (hchi0 t ht)
  · have : coefD3 S m = fun t ↦ 1 - kappa S m (S.tOne m) / kappa S m t * (1 + e4 S m) := rfl
    rw [this]
    exact continuousOn_const.sub ((continuousOn_const.div hκ hκ0).mul continuousOn_const)

/-- `d4` is continuous where `a`, `c2` and `χ` are and `χ ≠ 0`. -/
theorem continuousOn_coefD4 {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ}
    {I : Set ℝ} (ha : ContinuousOn (S.acoef P N1 k m) I) (hc2 : ContinuousOn (coefC2 P N1 k S m) I)
    (hchi : ContinuousOn (chi S m) I) (hchi0 : ∀ t ∈ I, chi S m t ≠ 0) :
    ContinuousOn (coefD4 P N1 k S m) I := by
  have : coefD4 P N1 k S m = fun t ↦
      S.acoef P N1 k m t * N P N1 m * chiOne S m / (S.sigma (m - 1) * S.Gam P N1 k m) -
        coefC2 P N1 k S m t * chiOne S m / chi S m t ^ 2 := rfl
  rw [this]
  exact (((ha.mul continuousOn_const).mul continuousOn_const).div_const _).sub
    ((hc2.mul continuousOn_const).div (hchi.pow 2) fun t ht ↦ pow_ne_zero 2 (hchi0 t ht))

/-- `vsh` is continuous where `Theta_m` and `Omega_m` are and `Theta_m ≠ 0`. -/
theorem continuousOn_vsh {P : DesignParams} {N1 : ℝ} {S : SkeletonReadout} {m : ℕ} {I : Set ℝ}
    (hΘ : ContinuousOn (S.Theta m) I) (hΩ : ContinuousOn (S.Omega m) I)
    (hΘ0 : ∀ t ∈ I, S.Theta m t ≠ 0) : ContinuousOn (vsh P N1 S m) I := by
  have : vsh P N1 S m = fun t ↦ S.sigma (m - 1) * (S.Omega m t / S.Theta m t) /
      (N P N1 m * chiOne S m) := rfl
  rw [this]
  exact (continuousOn_const.mul (hΩ.div hΘ hΘ0)).div_const _

/-- Along a solution of the stage field at `l` in `U th`, the family readout has invertible flow
maps, nonzero covectors, and positive vertical components for the top two layers. -/
theorem familyReadout_nondegenerate (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    {m : ℕ} (l : ℝ) {a b : ℝ}
    (hsol : ODE.SolvesOn
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).fieldAt
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l)
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).U
        (Protocol.protocolData W.CS P N1 k).th) a b
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).family
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l))
    (hth : 0 ≤ (Protocol.protocolData W.CS P N1 k).th.detLo ∧
      0 ≤ (Protocol.protocolData W.CS P N1 k).th.lenLo ∧
      0 ≤ (Protocol.protocolData W.CS P N1 k).th.z2Lo)
    (j : Fin (m + 1)) {t : ℝ} (ht : t ∈ Icc a b)
    (hw : Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) m ≤ t ∧
      t ≤ Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) m) :
    Mat2.det ((Protocol.familyReadout W P N1 k (m + 1) l).M (j.val + 1) t) ≠ 0 ∧
    (Protocol.familyReadout W P N1 k (m + 1) l).zeta (j.val + 1) t ≠ 0 ∧
    (m + 1 ≤ j.val + 2 →
      0 < (Protocol.familyReadout W P N1 k (m + 1) l).zeta (j.val + 1) t 1) := by
  have hU := hsol.mem t ht j
  rw [Bridge.familyReadout_M_eq W P N1 k l hw j, Bridge.familyReadout_zeta_eq W P N1 k l hw j]
  refine ⟨(hth.1.trans_lt hU.1).ne', ?_, fun hj ↦ hth.2.2.trans_lt (hU.2.2 hj)⟩
  exact norm_pos_iff.1 (hth.2.1.trans_lt hU.2.1)

end AffineCore.Skeleton.StageAux.SteerSystemBridge
