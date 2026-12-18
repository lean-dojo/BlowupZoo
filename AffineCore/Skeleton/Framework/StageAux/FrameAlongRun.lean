/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Framework.ODE.Propagator
public import AffineCore.Framework.ODE.Along
import AffineCore.Framework.ODE.Mat2Mathlib

/-!
# Growth of a flow map along a run

We bound the norm of a flow map `M_i` along a solution of the stage field, where `M_i' = D M_i` with
`D = Dbelow` the strain below layer `i`. Only the symmetric part of `D` stretches, and it is at most
half the sum of the ramped vorticities of the layers below (`opNorm_sym_Dbelow_le`, the majorant
`shearMajorant`). Writing a cotransformed vector in the frame of `ζ_i` as
`frameAlpha ζ_i + frameBeta ζ_i^⊥ / |ζ_i|²`, the coefficient `frameBeta` is conserved
(`frameBeta_const`) and `frameAlpha` moves by at most `2 |frameBeta|` times the integral of the
shear (`frameAlpha_increment`). With the covector length in `[ζlo, ζhi]` this bounds `‖M_i‖`
(`frame_norm_along_run`, `frame_norm_along_run_of_shears`).
-/

public section

noncomputable section

open Set MeasureTheory
open BoussinesqBlowup

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace FrameAlongRun

open Mat2 Readings BoussinesqBlowup.Tower

/-- The symmetric part of a finite sum of matrices is the sum of the symmetric parts. -/
private theorem sym_sum {ι : Type*} (s : Finset ι) (A : ι → Mat2) :
    Mat2.sym (∑ i ∈ s, A i) = ∑ i ∈ s, Mat2.sym (A i) := by
  induction s using Finset.cons_induction with
  | empty => simp [Mat2.sym, Mat2.transpose]
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, Mat2.sym_add, ih]

/-- The symmetric part of the shear `ehat^⊥ ⊗ ehat` has operator norm at most `1/2`. -/
private theorem opNorm_sym_outer_ehat_le {m : ℕ} (P : Planting m) (x : StageState m) (i : Fin m) :
    ‖Mat2.sym (Mat2.outer (Mat2.perp (ehat P x i)) (ehat P x i))‖ ≤ (2 : ℝ)⁻¹ := by
  by_cases hz : zeta P x i = 0
  · have he : ehat P x i = 0 := by
      unfold ehat Mat2.unitVec
      rw [hz, smul_zero]
    rw [he]
    have h0 : Mat2.outer (Mat2.perp (0 : R2)) (0 : R2) = 0 := by
      ext w
      simp [Mat2.outer_apply]
    rw [h0]
    have hs : Mat2.sym (0 : Mat2) = 0 := by unfold Mat2.sym Mat2.transpose; ext v; simp
    rw [hs, norm_zero]
    norm_num
  · have hu : ‖ehat P x i‖ = 1 := by
      unfold ehat Mat2.unitVec
      rw [norm_smul]
      simp [norm_ne_zero_iff.mpr hz]
    exact (Mat2.opNorm_sym_outer_half _ hu).le

/-- The symmetric part of `Dbelow` has norm at most half the sum of `|ramp_k Ω_k|` over the layers
below. -/
theorem opNorm_sym_Dbelow_le {m : ℕ} (eta : ℝ → ℝ) (P : Planting m) (t : ℝ) (x : StageState m)
    (psidot : ℝ) (j : ℕ) :
    ‖Mat2.sym (Dbelow eta P t x psidot j)‖ ≤
      (2 : ℝ)⁻¹ * ∑ k : Fin m, if k.val + 1 < j then |ramp eta P t k * x.Omega k| else 0 := by
  unfold Dbelow
  have hrot : Mat2.sym (psidot • Mat2.rotGen) = 0 := by
    rw [Mat2.sym_smul, Mat2.sym_rotGen]
    ext v
    simp
  rw [Mat2.sym_add, hrot, zero_add, sym_sum, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  split_ifs with hk
  · rw [Mat2.sym_smul, norm_smul, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right (opNorm_sym_outer_ehat_le P x k) (abs_nonneg _)
  · have hs : Mat2.sym (0 : Mat2) = 0 := by unfold Mat2.sym Mat2.transpose; ext v; simp
    rw [hs, norm_zero, mul_zero]

/-- Half the sum of `|ramp_k Ω_k|` over the layers below `j` along a trajectory, a majorant for the
symmetric part of the strain. -/
@[expose]
noncomputable def shearMajorant {m : ℕ} (eta : ℝ → ℝ) (P : Planting m) (x : ℝ → StageState m)
    (j : ℕ) (s : ℝ) : ℝ :=
  (2 : ℝ)⁻¹ * ∑ k : Fin m, if k.val + 1 < j then |ramp eta P s k * (x s).Omega k| else 0

/-- Along a solution of the stage field with a continuous ramp profile, `shearMajorant` is
continuous. -/
private theorem continuousOn_shearMajorant {m : ℕ} {eta : ℝ → ℝ} (heta : Continuous eta)
    {P : Planting m}
    {u : ℝ → StageState m → ℝ} {U : Set (StageState m)} {a b : ℝ} {x : ℝ → StageState m}
    (hx : ODE.SolvesOn (StageField.fieldWith eta P u) U a b x) (j : ℕ) :
    ContinuousOn (shearMajorant eta P x j) (Icc a b) := by
  unfold shearMajorant
  refine continuousOn_const.mul (continuousOn_finsetSum _ fun k _ ↦ ?_)
  split_ifs
  · refine ContinuousOn.abs (ContinuousOn.mul ?_ (Along.continuousOn_Omega hx k))
    unfold Readings.ramp
    exact (heta.comp (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn
  · exact continuousOn_const

/-- Along a solution of the stage field, `shearMajorant` is interval integrable. -/
private theorem intervalIntegrable_shearMajorant {m : ℕ} {eta : ℝ → ℝ} (heta : Continuous eta)
    {P : Planting m} {u : ℝ → StageState m → ℝ} {U : Set (StageState m)} {a b : ℝ}
    {x : ℝ → StageState m} (hx : ODE.SolvesOn (StageField.fieldWith eta P u) U a b x)
    (hab : a ≤ b) (j : ℕ) : IntervalIntegrable (shearMajorant eta P x j) volume a b :=
  (continuousOn_shearMajorant heta hx j).intervalIntegrable_of_Icc hab

/-- The symmetric part `(D + Dᵀ)/2` of the strain below `j` is bounded by `shearMajorant`. -/
private theorem opNorm_half_add_adjoint_Dbelow_le_shearMajorant {m : ℕ} (eta : ℝ → ℝ)
    (P : Planting m) (u : ℝ → StageState m → ℝ) (x : ℝ → StageState m) (j : ℕ) (s : ℝ) :
    ‖(2 : ℝ)⁻¹ • (Dbelow eta P s (x s) (u s (x s)) j +
        ContinuousLinearMap.adjoint (Dbelow eta P s (x s) (u s (x s)) j))‖ ≤
      shearMajorant eta P x j s :=
  opNorm_sym_Dbelow_le eta P s (x s) (u s (x s)) j

/-- With ramps in `[0, 1]` and `|Ω_k| ≤ B k`, `shearMajorant ≤ (1/2) Σ B k`. -/
theorem shearMajorant_le_of_boxes {m : ℕ} {eta : ℝ → ℝ} (heta : ∀ y : ℝ, 0 ≤ eta y ∧ eta y ≤ 1)
    (P : Planting m) (x : ℝ → StageState m) (j : ℕ) (s : ℝ) (B : Fin m → ℝ)
    (hB : ∀ k : Fin m, k.val + 1 < j → |(x s).Omega k| ≤ B k) :
    shearMajorant eta P x j s ≤ (2 : ℝ)⁻¹ * ∑ k : Fin m, if k.val + 1 < j then B k else 0 := by
  unfold shearMajorant
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) (by norm_num)
  split_ifs with hk
  · rw [abs_mul]
    obtain ⟨h0, h1⟩ := heta (P.Gam k * (s - P.tin k))
    have hr : |ramp eta P s k| ≤ 1 := by
      unfold Readings.ramp
      rw [abs_of_nonneg h0]
      exact h1
    calc |ramp eta P s k| * |(x s).Omega k| ≤ 1 * B k :=
          mul_le_mul hr (hB k hk) (abs_nonneg _) zero_le_one
      _ = B k := one_mul _
  · exact le_rfl

/-- With ramps in `[0, 1]` and `|Ω_k| ≤ B k` along the run, the integral of `shearMajorant` up to
`t` is at most `(1/2) Σ B k (t - a)`. -/
theorem integral_shearMajorant_le_of_boxes {m : ℕ} {eta : ℝ → ℝ} (heta : Continuous eta)
    (heta01 : ∀ y : ℝ, 0 ≤ eta y ∧ eta y ≤ 1) {P : Planting m} {u : ℝ → StageState m → ℝ}
    {U : Set (StageState m)} {a b : ℝ} {x : ℝ → StageState m}
    (hx : ODE.SolvesOn (StageField.fieldWith eta P u) U a b x) (j : ℕ) (B : Fin m → ℝ)
    (hB : ∀ s ∈ Icc a b, ∀ k : Fin m, k.val + 1 < j → |(x s).Omega k| ≤ B k)
    {t : ℝ} (ht : t ∈ Icc a b) :
    ∫ s in a..t, shearMajorant eta P x j s ≤
      ((2 : ℝ)⁻¹ * ∑ k : Fin m, if k.val + 1 < j then B k else 0) * (t - a) := by
  have hcont := (continuousOn_shearMajorant heta hx j).mono (Icc_subset_Icc le_rfl ht.2)
  calc ∫ s in a..t, shearMajorant eta P x j s
      ≤ ∫ _ in a..t, ((2 : ℝ)⁻¹ * ∑ k : Fin m, if k.val + 1 < j then B k else 0) := by
        refine intervalIntegral.integral_mono_on ht.1 (hcont.intervalIntegrable_of_Icc ht.1)
          intervalIntegrable_const fun s hs ↦ ?_
        exact shearMajorant_le_of_boxes heta01 P x j s B (hB s ⟨hs.1, hs.2.trans ht.2⟩)
    _ = ((2 : ℝ)⁻¹ * ∑ k : Fin m, if k.val + 1 < j then B k else 0) * (t - a) := by
        rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]

/-- The rotation `v ↦ v^⊥` is continuous. -/
theorem continuous_perp : Continuous (fun v : R2 ↦ Mat2.perp v) := by
  unfold Mat2.perp
  fun_prop

/-- The outer product `u ⊗ v` as `smulRightL` applied to `⟨v, ·⟩` and `u`. -/
private theorem outer_eq_smulRightL (u v : R2) :
    Mat2.outer u v = ContinuousLinearMap.smulRightL ℝ ℝ ℝ R2 R2 (innerSL ℝ v) u := by rfl

/-- Along a solution of the stage field with a continuous control and nonzero covectors below `j`,
`Dbelow` is continuous in time. -/
theorem continuousOn_Dbelow_along {m : ℕ} {eta : ℝ → ℝ} (heta : Continuous eta) {P : Planting m}
    {u : ℝ → StageState m → ℝ} {U : Set (StageState m)} {a b : ℝ} {x : ℝ → StageState m}
    (hx : ODE.SolvesOn (StageField.fieldWith eta P u) U a b x) (j : ℕ)
    (hu : ContinuousOn (fun s ↦ u s (x s)) (Icc a b))
    (hζ : ∀ k : Fin m, k.val + 1 < j → ∀ s ∈ Icc a b, Readings.zeta P (x s) k ≠ 0) :
    ContinuousOn (fun s ↦ Readings.Dbelow eta P s (x s) (u s (x s)) j) (Icc a b) := by
  unfold Readings.Dbelow
  refine (hu.smul continuousOn_const).add (continuousOn_finsetSum _ fun k _ ↦ ?_)
  split_ifs with hk
  · have he := Along.continuousOn_ehat hx k (hζ k hk)
    have hramp : Continuous (fun s ↦ Readings.ramp eta P s k) := by
      unfold Readings.ramp
      exact heta.comp (continuous_const.mul (continuous_id.sub continuous_const))
    have hcoef : ContinuousOn (fun s ↦ Readings.ramp eta P s k * (x s).Omega k) (Icc a b) :=
      hramp.continuousOn.mul (Along.continuousOn_Omega hx k)
    have houter : ContinuousOn
        (fun s ↦ Mat2.outer (Mat2.perp (Readings.ehat P (x s) k)) (Readings.ehat P (x s) k))
        (Icc a b) := by
      simp only [outer_eq_smulRightL]
      exact (((ContinuousLinearMap.smulRightL ℝ ℝ ℝ R2 R2).continuous.comp_continuousOn
        ((innerSL ℝ).continuous.comp_continuousOn he)).clm_apply
        (continuous_perp.comp_continuousOn he))
    exact hcoef.smul houter
  · exact continuousOn_const

/-- If `M` has derivative `M'` at `t`, then `s ↦ M s ∘ C` has derivative `M' ∘ C`. -/
private theorem hasDerivAt_comp_const {M : ℝ → Mat2} {M' C : Mat2} {t : ℝ} (h : HasDerivAt M M' t) :
    HasDerivAt (fun s ↦ (M s).comp C) (M'.comp C) t := by
  have := h.clm_comp (hasDerivAt_const t C)
  simpa using this

/-- Along a solution of the stage field with `det M_i = 1`, continuous strain, covector length in
`[ζlo, ζhi]` and the symmetric strain seen by `ζ_i` bounded by `g`, the norm of `M_i(t)` is at most
`‖M_i(a)‖ ((ζhi / |ζ(a)|) (1 + 2 (|ζ(a)| / ζlo)² ∫ g) + |ζ(a)| / ζlo)`. -/
private theorem frame_norm_along_run {m : ℕ} {eta : ℝ → ℝ} {P : Planting m}
    {u : ℝ → StageState m → ℝ} {U : Set (StageState m)} {a b : ℝ} {x : ℝ → StageState m}
    (hx : ODE.SolvesOn (StageField.fieldWith eta P u) U a b x) (i : Fin m)
    (hdet : ∀ s ∈ Icc a b, Mat2.det ((x s).M i) = 1)
    (hD : ContinuousOn (fun s ↦ Readings.Dbelow eta P s (x s) (u s (x s)) (i.val + 1)) (Icc a b))
    {ζlo ζhi : ℝ} (hζlo : 0 < ζlo)
    (hζ : ∀ s ∈ Icc a b, ζlo ≤ ‖Readings.zeta P (x s) i‖ ∧ ‖Readings.zeta P (x s) i‖ ≤ ζhi)
    {g : ℝ → ℝ} (hg_int : IntervalIntegrable g volume a b)
    (hg : ∀ s ∈ Ioo a b,
      ‖(2 : ℝ)⁻¹ • (Readings.Dbelow eta P s (x s) (u s (x s)) (i.val + 1) +
        ContinuousLinearMap.adjoint (Readings.Dbelow eta P s (x s) (u s (x s)) (i.val + 1)))‖ ≤ g s)
    {t : ℝ} (ht : t ∈ Icc a b) :
    ‖(x t).M i‖ ≤ ‖(x a).M i‖ *
      ((ζhi / ‖Readings.zeta P (x a) i‖) *
          (1 + 2 * (‖Readings.zeta P (x a) i‖ / ζlo) ^ 2 * ∫ s in a..t, g s) +
        ‖Readings.zeta P (x a) i‖ / ζlo) := by
  have hab : a ≤ b := ht.1.trans ht.2
  have ha : a ∈ Icc a b := left_mem_Icc.2 hab
  set D : ℝ → Mat2 := fun s ↦ Readings.Dbelow eta P s (x s) (u s (x s)) (i.val + 1)
  set Ma : Mat2 := (x a).M i with hMa
  set za : R2 := Readings.zeta P (x a) i
  have hda : Mat2.det Ma = 1 := hdet a ha
  have hda0 : Mat2.det Ma ≠ 0 := by rw [hda]; exact one_ne_zero
  have hza_lo : ζlo ≤ ‖za‖ := (hζ a ha).1
  have hza_pos : 0 < ‖za‖ := hζlo.trans_le hza_lo
  have hza_ne : za ≠ 0 := norm_pos_iff.1 hza_pos
  have hζhi : 0 ≤ ζhi := (norm_nonneg _).trans (hζ a ha).2
  set Mai : Mat2 := Mat2.transpose (Mat2.cotrans Ma) with hMai
  set N : ℝ → Mat2 := fun s ↦ ((x s).M i).comp Mai
  have hMc : ContinuousOn (fun s ↦ (x s).M i) (Icc a b) :=
    (StageState.continuous_M i).comp_continuousOn hx.cont
  have hNc : ContinuousOn N (Icc a b) := hMc.clm_comp continuousOn_const
  have hNd : ∀ s ∈ Ioo a b, HasDerivAt N ((D s).comp (N s)) s := by
    intro s hs
    have h := hasDerivAt_comp_const (C := Mai) (Along.hasDerivAt_M hx hs i)
    rw [ContinuousLinearMap.comp_assoc] at h
    exact h
  have hN0 : N a = ContinuousLinearMap.id ℝ R2 := by
    change ((x a).M i).comp Mai = _
    rw [← hMa, hMai]
    exact Mat2.comp_transpose_cotrans Ma hda0
  have htr : ∀ s ∈ Icc a b, Mat2.tr (D s) = 0 := fun s _ ↦
    Readings.tr_Dbelow eta P s (x s) (u s (x s)) (i.val + 1)
  have hNdet : ∀ s ∈ Icc a b, Mat2.det (N s) = 1 := fun s hs ↦ by
    rw [ODE.det_const_of_traceFree hNc hNd (fun τ hτ ↦ htr τ (Ioo_subset_Icc_self hτ)) s hs, hN0,
      Mat2.det_id]
  have hMN : ∀ s, (N s).comp Ma = (x s).M i := by
    intro s
    change (((x s).M i).comp Mai).comp Ma = _
    rw [ContinuousLinearMap.comp_assoc, hMai, Mat2.transpose_cotrans_comp Ma hda0,
      ContinuousLinearMap.comp_id]
  set p : R2 := ‖za‖⁻¹ • za with hp
  have hpn : ‖p‖ = 1 := by
    rw [hp, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hza_pos.ne']
  have hcov : ∀ s ∈ Icc a b, Mat2.cotrans (N s) p = ‖za‖⁻¹ • Readings.zeta P (x s) i := by
    intro s hs
    have hNs : Mat2.det (N s) ≠ 0 := by rw [hNdet s hs]; exact one_ne_zero
    have hMs : Mat2.det ((x s).M i) ≠ 0 := by rw [hdet s hs]; exact one_ne_zero
    symm
    apply Mat2.eq_cotrans_of_transpose_apply (N s) hNs
    change Mat2.transpose (((x s).M i).comp Mai) (‖za‖⁻¹ • Mat2.cotrans ((x s).M i) (P.p i)) = p
    have h1 : Mat2.transpose (((x s).M i).comp Mai) =
        (Mat2.transpose Mai).comp (Mat2.transpose ((x s).M i)) := by
      simp only [Mat2.transpose_eq_adjoint, ContinuousLinearMap.adjoint_comp]
    have h2 : Mat2.transpose Mai = Mat2.cotrans Ma := by
      rw [hMai]
      simp only [Mat2.transpose_eq_adjoint, ContinuousLinearMap.adjoint_adjoint]
    rw [h1, h2, ContinuousLinearMap.map_smul, ContinuousLinearMap.comp_apply]
    have h3 := congrArg (fun T : Mat2 ↦ T (P.p i))
      (Mat2.transpose_comp_cotrans ((x s).M i) hMs)
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.coe_id',
      id_eq] at h3
    rw [h3]
    rfl
  have hζN : ∀ s ∈ Icc a b, ζlo / ‖za‖ ≤ ‖Mat2.cotrans (N s) p‖ ∧
      ‖Mat2.cotrans (N s) p‖ ≤ ζhi / ‖za‖ := by
    intro s hs
    rw [hcov s hs, norm_smul, norm_inv, norm_norm, div_eq_inv_mul, div_eq_inv_mul]
    exact ⟨mul_le_mul_of_nonneg_left (hζ s hs).1 (inv_nonneg.2 hza_pos.le),
      mul_le_mul_of_nonneg_left (hζ s hs).2 (inv_nonneg.2 hza_pos.le)⟩
  obtain ⟨-, -, -, hN⟩ := ODE.triangular_propagator_of_hasDerivAt (div_pos hζlo hza_pos) hD htr
    hNc hNd hN0 hpn hζN t ht
  have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc le_rfl ht.2
  have hsymc : ContinuousOn (fun s ↦ ‖Mat2.sym (D s)‖) (Icc a b) :=
    (Mat2.continuous_sym.comp_continuousOn hD).norm
  have hI : (∫ s in a..t, ‖Mat2.sym (D s)‖) ≤ ∫ s in a..t, g s := by
    apply intervalIntegral.integral_mono_on_of_le_Ioo ht.1
      ((hsymc.mono hsub).mono (by rw [uIcc_of_le ht.1]) |>.intervalIntegrable)
      (hg_int.mono_set (by rw [uIcc_of_le ht.1, uIcc_of_le hab]; exact hsub))
    intro s hs
    exact hg s ⟨hs.1, hs.2.trans_le ht.2⟩
  have hbr : (ζhi / ‖za‖) * (1 + 2 * ((ζlo / ‖za‖) ^ 2)⁻¹ * ∫ s in a..t, ‖Mat2.sym (D s)‖) +
      (ζlo / ‖za‖)⁻¹ ≤
      (ζhi / ‖za‖) * (1 + 2 * (‖za‖ / ζlo) ^ 2 * ∫ s in a..t, g s) + ‖za‖ / ζlo := by
    have hq : ((ζlo / ‖za‖) ^ 2)⁻¹ = (‖za‖ / ζlo) ^ 2 := by rw [← inv_pow, inv_div]
    rw [hq, inv_div]
    have h0 : 0 ≤ ζhi / ‖za‖ := div_nonneg hζhi hza_pos.le
    have h1 : 0 ≤ 2 * (‖za‖ / ζlo) ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hI h1]
  calc ‖(x t).M i‖ = ‖(N t).comp Ma‖ := by rw [hMN t]
    _ ≤ ‖N t‖ * ‖Ma‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ = ‖Ma‖ * ‖N t‖ := mul_comm _ _
    _ ≤ ‖Ma‖ * ((ζhi / ‖za‖) * (1 + 2 * (‖za‖ / ζlo) ^ 2 * ∫ s in a..t, g s) + ‖za‖ / ζlo) :=
        mul_le_mul_of_nonneg_left (hN.trans hbr) (norm_nonneg _)

/-- `frame_norm_along_run` with `g = shearMajorant`. -/
theorem frame_norm_along_run_of_shears {m : ℕ} {eta : ℝ → ℝ} (heta : Continuous eta)
    {P : Planting m} {u : ℝ → StageState m → ℝ} {U : Set (StageState m)} {a b : ℝ}
    {x : ℝ → StageState m} (hx : ODE.SolvesOn (StageField.fieldWith eta P u) U a b x) (i : Fin m)
    (hdet : ∀ s ∈ Icc a b, Mat2.det ((x s).M i) = 1)
    (hD : ContinuousOn (fun s ↦ Readings.Dbelow eta P s (x s) (u s (x s)) (i.val + 1)) (Icc a b))
    {ζlo ζhi : ℝ} (hζlo : 0 < ζlo)
    (hζ : ∀ s ∈ Icc a b, ζlo ≤ ‖Readings.zeta P (x s) i‖ ∧ ‖Readings.zeta P (x s) i‖ ≤ ζhi)
    {t : ℝ} (ht : t ∈ Icc a b) :
    ‖(x t).M i‖ ≤ ‖(x a).M i‖ *
      ((ζhi / ‖Readings.zeta P (x a) i‖) *
          (1 + 2 * (‖Readings.zeta P (x a) i‖ / ζlo) ^ 2 *
            ∫ s in a..t, shearMajorant eta P x (i.val + 1) s) +
        ‖Readings.zeta P (x a) i‖ / ζlo) :=
  frame_norm_along_run hx i hdet hD hζlo hζ
    (intervalIntegrable_shearMajorant heta hx (ht.1.trans ht.2) (i.val + 1))
    (fun s _ ↦ opNorm_half_add_adjoint_Dbelow_le_shearMajorant eta P u x (i.val + 1) s) ht

/-- The coefficient along `ζ_i` of the cotransformed vector `Mat2.cotrans (M_i) η₀`, divided by
`|ζ_i|²`. -/
@[expose] noncomputable def frameAlpha {m : ℕ} (P : Planting m) (y : StageState m) (i : Fin m)
    (η₀ : R2) : ℝ :=
  inner ℝ (Mat2.cotrans (y.M i) η₀) (Readings.zeta P y i) / ‖Readings.zeta P y i‖ ^ 2

/-- The determinant `det2 (ζ_i, Mat2.cotrans (M_i) η₀)`, the coefficient across `ζ_i`. -/
@[expose]
noncomputable def frameBeta {m : ℕ} (P : Planting m) (y : StageState m) (i : Fin m) (η₀ : R2) : ℝ :=
  det2 (Readings.zeta P y i) (Mat2.cotrans (y.M i) η₀)

/-- `⟨ξ, ζ⟩² + det2(ζ, ξ)² = |ξ|² |ζ|²` in the plane. -/
private theorem inner_sq_add_det2_sq (ξ ζ : R2) :
    inner ℝ ξ ζ ^ 2 + det2 ζ ξ ^ 2 = ‖ξ‖ ^ 2 * ‖ζ‖ ^ 2 := by
  rw [inner_coord, normSq_coord, normSq_coord]
  unfold det2
  ring

/-- `|ξ| ≤ |⟨ξ, ζ⟩ / |ζ|²| |ζ| + |det2(ζ, ξ)| / |ζ|` for `ζ ≠ 0`. -/
private theorem norm_le_of_cell (ξ ζ : R2) (hζ : ζ ≠ 0) :
    ‖ξ‖ ≤ |inner ℝ ξ ζ / ‖ζ‖ ^ 2| * ‖ζ‖ + |det2 ζ ξ| / ‖ζ‖ := by
  have hid := inner_sq_add_det2_sq ξ ζ
  set a := |inner ℝ ξ ζ / ‖ζ‖ ^ 2| * ‖ζ‖ with ha
  set c := |det2 ζ ξ| / ‖ζ‖ with hc
  have ha0 : 0 ≤ a := by positivity
  have hc0 : 0 ≤ c := by positivity
  have ha2 : a ^ 2 = inner ℝ ξ ζ ^ 2 / ‖ζ‖ ^ 2 := by grind
  have hc2 : c ^ 2 = det2 ζ ξ ^ 2 / ‖ζ‖ ^ 2 := by
    rw [hc, div_pow, sq_abs]
  have hsum : ‖ξ‖ ^ 2 = a ^ 2 + c ^ 2 := by
    rw [ha2, hc2, ← add_div, hid]
    field_simp
  have hsq : ‖ξ‖ ^ 2 ≤ (a + c) ^ 2 := by nlinarith [mul_nonneg ha0 hc0]
  by_contra h
  push Not at h
  have : (a + c) ^ 2 < ‖ξ‖ ^ 2 := by nlinarith
  linarith

/-- If `det M_i = 1` and `frameAlpha` and `frameBeta` are bounded by `A` and `B` for every unit
vector, then `‖M_i‖ ≤ A |ζ_i| + B / |ζ_i|`. -/
theorem frame_norm_le_of_cell {m : ℕ} (P : Planting m) (y : StageState m) (i : Fin m)
    (hdet : Mat2.det (y.M i) = 1) (hζ : Readings.zeta P y i ≠ 0) {A B : ℝ}
    (hα : ∀ η₀ : R2, ‖η₀‖ = 1 → |frameAlpha P y i η₀| ≤ A)
    (hβ : ∀ η₀ : R2, ‖η₀‖ = 1 → |frameBeta P y i η₀| ≤ B) :
    ‖y.M i‖ ≤ A * ‖Readings.zeta P y i‖ + B / ‖Readings.zeta P y i‖ := by
  have hn : 0 < ‖Readings.zeta P y i‖ := norm_pos_iff.mpr hζ
  have he : ‖(e 0 : R2)‖ = 1 := by simp [e]
  have hA : 0 ≤ A := (abs_nonneg _).trans (hα _ he)
  have hB : 0 ≤ B := (abs_nonneg _).trans (hβ _ he)
  have hC : 0 ≤ A * ‖Readings.zeta P y i‖ + B / ‖Readings.zeta P y i‖ := by positivity
  rw [← Mat2.opNorm_cotrans_of_det_one _ hdet]
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun v ↦ ?_
  by_cases hv : v = 0
  · rw [hv, map_zero, norm_zero, mul_zero]
  · have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
    set η₀ : R2 := (1 / ‖v‖) • v with hη
    have hη1 : ‖η₀‖ = 1 := by
      rw [hη, norm_smul]
      simp [hvn.ne']
    have hvη : v = ‖v‖ • η₀ := by cas
    have hξ := norm_le_of_cell (Mat2.cotrans (y.M i) η₀) (Readings.zeta P y i) hζ
    have h1 : ‖Mat2.cotrans (y.M i) η₀‖ ≤ A * ‖Readings.zeta P y i‖ +
        B / ‖Readings.zeta P y i‖ := by
      refine hξ.trans (add_le_add ?_ ?_)
      · exact mul_le_mul_of_nonneg_right (hα η₀ hη1) hn.le
      · exact div_le_div_of_nonneg_right (hβ η₀ hη1) hn.le
    calc ‖Mat2.cotrans (y.M i) v‖ = ‖v‖ * ‖Mat2.cotrans (y.M i) η₀‖ := by
          rw [hvη, map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg hvn.le, ← hvη]
      _ ≤ ‖v‖ * (A * ‖Readings.zeta P y i‖ + B / ‖Readings.zeta P y i‖) :=
          mul_le_mul_of_nonneg_left h1 hvn.le
      _ = (A * ‖Readings.zeta P y i‖ + B / ‖Readings.zeta P y i‖) * ‖v‖ := mul_comm _ _

/-- Algebraic identity for the numerator of the derivative of `frameAlpha`: it is
`-2 det2(ζ, ξ) ⟨ζ^⊥, sym D ζ⟩`. -/
private theorem alphaDot_numerator_eq (D : Mat2) (ζ ξ : R2) :
    (-inner ℝ (Mat2.transpose D ξ) ζ - inner ℝ ξ (Mat2.transpose D ζ)) * ‖ζ‖ ^ 2 -
        inner ℝ ξ ζ * (-(2 * inner ℝ (Mat2.transpose D ζ) ζ)) =
      -(2 * det2 ζ ξ * inner ℝ (Mat2.perp ζ) (Mat2.sym D ζ)) := by
  have hsym : ∀ i : Fin 2, (Mat2.sym D ζ) i = (2 : ℝ)⁻¹ * ((D ζ) i + (Mat2.transpose D ζ) i) := by
    intro i
    rw [Mat2.sym_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
  simp only [inner_coord, normSq_coord, hsym, (Mat2.perp_coord ζ).1,
      (Mat2.perp_coord ζ).2,
    Mat2.apply_coord, Mat2.entry_transpose]
  unfold det2
  ring

/-- The numerator of the derivative of `frameAlpha` is at most `2 |det2(ζ, ξ)| ‖sym D‖ |ζ|²`. -/
private theorem alphaDot_numerator_bound (D : Mat2) (ζ ξ : R2) (hζ : ζ ≠ 0) :
    |((-inner ℝ (Mat2.transpose D ξ) ζ - inner ℝ ξ (Mat2.transpose D ζ)) * ‖ζ‖ ^ 2 -
        inner ℝ ξ ζ * (-(2 * inner ℝ (Mat2.transpose D ζ) ζ)))| ≤
      2 * |det2 ζ ξ| * ‖Mat2.sym D‖ * ‖ζ‖ ^ 2 := by
  have _ := hζ
  rw [alphaDot_numerator_eq, abs_neg, abs_mul, abs_mul, abs_two]
  have h1 : |inner ℝ (Mat2.perp ζ) (Mat2.sym D ζ)| ≤ ‖Mat2.sym D‖ * ‖ζ‖ ^ 2 :=
    calc |inner ℝ (Mat2.perp ζ) (Mat2.sym D ζ)| ≤ ‖Mat2.perp ζ‖ * ‖Mat2.sym D ζ‖ :=
          abs_real_inner_le_norm _ _
      _ ≤ ‖ζ‖ * (‖Mat2.sym D‖ * ‖ζ‖) := by
          rw [Mat2.norm_perp_eq]
          exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ = ‖Mat2.sym D‖ * ‖ζ‖ ^ 2 := by ring
  calc 2 * |det2 ζ ξ| * |inner ℝ (Mat2.perp ζ) (Mat2.sym D ζ)|
      ≤ 2 * |det2 ζ ξ| * (‖Mat2.sym D‖ * ‖ζ‖ ^ 2) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 2 * |det2 ζ ξ| * ‖Mat2.sym D‖ * ‖ζ‖ ^ 2 := by ring

/-- Along a solution of the stage field with invertible `M_i`, `frameBeta` is constant in time. -/
theorem frameBeta_const {m : ℕ} {eta : ℝ → ℝ} {P : Planting m} {u : ℝ → StageState m → ℝ}
    {U : Set (StageState m)} {a b : ℝ} {x : ℝ → StageState m}
    (hx : ODE.SolvesOn (StageField.fieldWith eta P u) U a b x) (i : Fin m) (η₀ : R2)
    (hdet : ∀ s ∈ Icc a b, Mat2.det ((x s).M i) ≠ 0) :
    ∀ s ∈ Icc a b, frameBeta P (x s) i η₀ = frameBeta P (x a) i η₀ := by
  have hM : ContinuousOn (fun s ↦ (x s).M i) (Icc a b) :=
    (StageState.continuous_M i).comp_continuousOn hx.cont
  exact ODE.wedge_const (D := fun s ↦ Readings.Dbelow eta P s (x s) (u s (x s)) (i.val + 1))
    (Along.continuousOn_zeta hx i hdet)
    ((Mat2.continuousOn_cotrans_apply η₀).comp hM fun s hs ↦ hdet s hs)
    (fun s hs ↦ Along.hasDerivAt_zeta hx hs i (hdet s (Ioo_subset_Icc_self hs)))
    (fun s hs ↦ Mat2.hasDerivAt_cotrans_apply (Along.hasDerivAt_M hx hs i)
      (hdet s (Ioo_subset_Icc_self hs)) η₀)
    (fun s _ ↦ Readings.tr_Dbelow eta P s (x s) (u s (x s)) (i.val + 1))

/-- Along a solution of the stage field, `frameAlpha` moves by at most `2 |frameBeta|` times the
integral of the bound `g` on the symmetric strain seen by `ζ_i`. -/
theorem frameAlpha_increment {m : ℕ} {eta : ℝ → ℝ} {P : Planting m} {u : ℝ → StageState m → ℝ}
    {U : Set (StageState m)} {a b : ℝ} {x : ℝ → StageState m}
    (hx : ODE.SolvesOn (StageField.fieldWith eta P u) U a b x) (i : Fin m) (η₀ : R2)
    (hdet : ∀ s ∈ Icc a b, Mat2.det ((x s).M i) ≠ 0)
    (hζ : ∀ s ∈ Icc a b, Readings.zeta P (x s) i ≠ 0)
    (hD : ContinuousOn (fun s ↦ Readings.Dbelow eta P s (x s) (u s (x s)) (i.val + 1)) (Icc a b))
    {g : ℝ → ℝ} (hgi : IntervalIntegrable g volume a b)
    (hg : ∀ s ∈ Ioo a b, ‖Mat2.sym (Readings.Dbelow eta P s (x s) (u s (x s)) (i.val + 1))‖ /
        ‖Readings.zeta P (x s) i‖ ^ 2 ≤ g s)
    {t : ℝ} (ht : t ∈ Icc a b) :
    |frameAlpha P (x t) i η₀ - frameAlpha P (x a) i η₀| ≤
      2 * |frameBeta P (x a) i η₀| * ∫ s in a..t, g s := by
  have hab : a ≤ b := ht.1.trans ht.2
  set D : ℝ → Mat2 := fun s ↦ Readings.Dbelow eta P s (x s) (u s (x s)) (i.val + 1)
  set ζ : ℝ → R2 := fun s ↦ Readings.zeta P (x s) i
  set ξ : ℝ → R2 := fun s ↦ Mat2.cotrans ((x s).M i) η₀
  have hM : ContinuousOn (fun s ↦ (x s).M i) (Icc a b) :=
    (StageState.continuous_M i).comp_continuousOn hx.cont
  have hζc : ContinuousOn ζ (Icc a b) := Along.continuousOn_zeta hx i hdet
  have hξc : ContinuousOn ξ (Icc a b) :=
    (Mat2.continuousOn_cotrans_apply η₀).comp hM fun s hs ↦ hdet s hs
  have hζd : ∀ s ∈ Ioo a b, HasDerivAt ζ (-(Mat2.transpose (D s) (ζ s))) s := fun s hs ↦
    Along.hasDerivAt_zeta hx hs i (hdet s (Ioo_subset_Icc_self hs))
  have hξd : ∀ s ∈ Ioo a b, HasDerivAt ξ (-(Mat2.transpose (D s) (ξ s))) s := fun s hs ↦
    Mat2.hasDerivAt_cotrans_apply (Along.hasDerivAt_M hx hs i) (hdet s (Ioo_subset_Icc_self hs)) η₀
  set f : ℝ → ℝ := fun s ↦ inner ℝ (ξ s) (ζ s)
  set q : ℝ → ℝ := fun s ↦ ‖ζ s‖ ^ 2 with hqdef
  have hq_eq : ∀ s, q s = inner ℝ (ζ s) (ζ s) := fun s ↦ by cas
  have hqpos : ∀ s ∈ Icc a b, 0 < q s := fun s hs ↦ by
    rw [hqdef]; exact pow_pos (norm_pos_iff.2 (hζ s hs)) 2
  have hfc : ContinuousOn f (Icc a b) := hξc.inner hζc
  have hqc : ContinuousOn q (Icc a b) := hζc.norm.pow 2
  have hα : ∀ s, frameAlpha P (x s) i η₀ = f s / q s := fun s ↦ rfl
  set f' : ℝ → ℝ := fun s ↦
    -inner ℝ (Mat2.transpose (D s) (ξ s)) (ζ s) - inner ℝ (ξ s) (Mat2.transpose (D s) (ζ s))
    with hf'def
  set q' : ℝ → ℝ := fun s ↦ -(2 * inner ℝ (Mat2.transpose (D s) (ζ s)) (ζ s)) with hq'def
  set α' : ℝ → ℝ := fun s ↦ (f' s * q s - f s * q' s) / q s ^ 2 with hα'def
  have hfd : ∀ s ∈ Ioo a b, HasDerivAt f (f' s) s := by
    intro s hs
    have h := (hξd s hs).inner ℝ (hζd s hs)
    refine h.congr_deriv ?_
    simp only [hf'def, inner_neg_right, inner_neg_left]
    ring
  have hqd : ∀ s ∈ Ioo a b, HasDerivAt q (q' s) s := by
    intro s hs
    have h := (hζd s hs).inner ℝ (hζd s hs)
    have hfun : q = fun s ↦ inner ℝ (ζ s) (ζ s) := funext hq_eq
    rw [hfun]
    refine h.congr_deriv ?_
    simp only [hq'def, inner_neg_right, real_inner_comm (ζ s)]
    ring
  have hαd : ∀ s ∈ Ioo a b, HasDerivAt (fun τ ↦ frameAlpha P (x τ) i η₀) (α' s) s := by
    intro s hs
    have h := (hfd s hs).div (hqd s hs) (hqpos s (Ioo_subset_Icc_self hs)).ne'
    simp only [hα]
    exact h
  have hβ := frameBeta_const hx i η₀ hdet
  have hbound : ∀ s ∈ Ioo a b, |α' s| ≤ 2 * |frameBeta P (x a) i η₀| * g s := by
    intro s hs
    have hs' := Ioo_subset_Icc_self hs
    have hnum := alphaDot_numerator_bound (D s) (ζ s) (ξ s) (hζ s hs')
    have hqs := hqpos s hs'
    rw [hα'def, abs_div, abs_of_pos (pow_pos hqs 2), div_le_iff₀ (pow_pos hqs 2)]
    have hβs : frameBeta P (x s) i η₀ = frameBeta P (x a) i η₀ := hβ s hs'
    have hβs' : det2 (ζ s) (ξ s) = frameBeta P (x a) i η₀ := hβs
    rw [hβs'] at hnum
    have hgq : ‖Mat2.sym (D s)‖ ≤ g s * q s := by
      have := hg s hs
      rwa [div_le_iff₀ hqs] at this
    calc |f' s * q s - f s * q' s| ≤ 2 * |frameBeta P (x a) i η₀| * ‖Mat2.sym (D s)‖ * ‖ζ s‖ ^ 2 :=
          hnum
      _ ≤ 2 * |frameBeta P (x a) i η₀| * (g s * q s) * q s := by
          rw [hqdef]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hgq (by positivity)) (by positivity)
      _ = 2 * |frameBeta P (x a) i η₀| * g s * q s ^ 2 := by ring
  have htr : ContinuousOn (fun s ↦ Mat2.transpose (D s)) (Icc a b) :=
    Mat2.continuous_transpose.comp_continuousOn hD
  have hf'c : ContinuousOn f' (Icc a b) :=
    ((htr.clm_apply hξc).inner hζc).neg.sub (hξc.inner (htr.clm_apply hζc))
  have hq'c : ContinuousOn q' (Icc a b) :=
    (continuousOn_const.mul ((htr.clm_apply hζc).inner hζc)).neg
  have hα'c : ContinuousOn α' (Icc a b) :=
    ((hf'c.mul hqc).sub (hfc.mul hq'c)).div (hqc.pow 2) fun s hs ↦ (pow_pos (hqpos s hs) 2).ne'
  have hαc : ContinuousOn (fun τ ↦ frameAlpha P (x τ) i η₀) (Icc a b) := by
    simp only [hα]
    exact hfc.div hqc fun s hs ↦ (hqpos s hs).ne'
  have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc le_rfl ht.2
  have hα'i : IntervalIntegrable α' volume a t :=
    ((hα'c.mono hsub).mono (by rw [uIcc_of_le ht.1])).intervalIntegrable
  have hgi' : IntervalIntegrable g volume a t :=
    hgi.mono_set (by rw [uIcc_of_le ht.1, uIcc_of_le hab]; exact hsub)
  have hftc : (∫ s in a..t, α' s) = frameAlpha P (x t) i η₀ - frameAlpha P (x a) i η₀ :=
    intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.1 (hαc.mono hsub)
      (fun s hs ↦ (hαd s ⟨hs.1, hs.2.trans_le ht.2⟩).hasDerivWithinAt) hα'i
  have hKi : IntervalIntegrable (fun s ↦ 2 * |frameBeta P (x a) i η₀| * g s) volume a t :=
    hgi'.const_mul _
  have hup : (∫ s in a..t, α' s) ≤ ∫ s in a..t, 2 * |frameBeta P (x a) i η₀| * g s :=
    intervalIntegral.integral_mono_on_of_le_Ioo ht.1 hα'i hKi fun s hs ↦
      (le_abs_self _).trans (hbound s ⟨hs.1, hs.2.trans_le ht.2⟩)
  have hdn : (∫ s in a..t, -α' s) ≤ ∫ s in a..t, 2 * |frameBeta P (x a) i η₀| * g s :=
    intervalIntegral.integral_mono_on_of_le_Ioo ht.1 hα'i.neg hKi fun s hs ↦
      (neg_le_abs _).trans (hbound s ⟨hs.1, hs.2.trans_le ht.2⟩)
  rw [intervalIntegral.integral_neg] at hdn
  rw [intervalIntegral.integral_const_mul] at hup hdn
  rw [← hftc]
  exact abs_le.2 ⟨by linarith, hup⟩

end FrameAlongRun
end StageAux
end Skeleton
end AffineCore

end
