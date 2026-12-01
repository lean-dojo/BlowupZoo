/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import EulerBlowup.Evolution.PDE.Interface

/-!
# Speed and excursion of the base node

Row 11 for the base node: above a threshold, with the centre speed bound and node 1 close to the
centre, the base node satisfies `Lnode0` (`row11_Lnode0_speed_ring`), and with the distance bound
of the centre it satisfies the excursion row (`row11_Lnode0_exc_ring`). The steering flow is a
rotation about the centre (`row11_Lnode0_ring_aux_steerH`, `row11_Lnode0_ring_aux_vSt_perp`), so
the base node stays within the distance travelled by the centre and its velocity is at most
`16 |Ω₀| D² s / r₀` (`row11_vNode0_le_of_dTot_le`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal

namespace EulerBlowup.Ring
open BoussinesqBlowup
namespace Tower

/-- Partial derivatives of the base stream function `A cos(N₀(⟪ξ, z - x_c⟫ + c)) F₀(z)` by the
product rule. -/
private theorem row11_Lnode0_ring_aux_pd (A N0 c : ℝ) (ξ xc : R2) (F0 : R2 → ℝ)
    (hF : Differentiable ℝ F0)
    (y : R2) (j : Fin 2) :
    pd j (fun z ↦ A * Real.cos (N0 * (inner ℝ ξ (z - xc) + c)) * F0 z) y =
      A * Real.cos (N0 * (inner ℝ ξ (y - xc) + c)) * pd j F0 y
        - A * N0 * Real.sin (N0 * (inner ℝ ξ (y - xc) + c)) * ξ j * F0 y := by
  have hX : HasFDerivAt (fun z : R2 ↦ inner ℝ ξ (z - xc) + c) (innerSL ℝ ξ) y := by
    have h1 : HasFDerivAt (fun z : R2 ↦ inner ℝ ξ (z - xc))
        ((innerSL ℝ ξ).comp (ContinuousLinearMap.id ℝ R2)) y :=
      (innerSL ℝ ξ).hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const xc)
    rw [ContinuousLinearMap.comp_id] at h1
    exact h1.add_const c
  have hcos : HasFDerivAt (fun z : R2 ↦ A * Real.cos (N0 * (inner ℝ ξ (z - xc) + c)))
      (A • (-Real.sin (N0 * (inner ℝ ξ (y - xc) + c)) • (N0 • innerSL ℝ ξ))) y :=
    ((hX.const_mul N0).cos).const_mul A
  unfold pd
  rw [fderiv_fun_mul hcos.differentiableAt (hF y), hcos.fderiv]
  rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
  simp only [smul_apply, smul_eq_mul, innerSL_apply_apply, neg_mul]
  have hξ : inner ℝ ξ (e j) = ξ j := by
    unfold e; rw [EuclideanSpace.inner_single_right]; simp
  rw [hξ]
  ring

/-- The axisymmetric velocity of the base stream function, written as a wave term along `Jξ` and a
profile term, and its norm bound by `r⁻¹(|A| |N₀| |sin| |F₀| ‖ξ‖ + |A| ‖∇^⊥F₀‖)`. -/
theorem row11_Lnode0_ring_aux_vOfPsi (g : RingGeom) (A N0 c : ℝ) (ξ xc : R2) (F0 : R2 → ℝ)
    (hF : Differentiable ℝ F0) (y : R2) :
    vOfPsi g (fun z ↦ A * Real.cos (N0 * (inner ℝ ξ (z - xc) + c)) * F0 z) y =
      ((g.rad y)⁻¹ * (A * N0 * Real.sin (N0 * (inner ℝ ξ (y - xc) + c)) * F0 y)) • Frame.rotJ ξ
        + (-((g.rad y)⁻¹ * (A * Real.cos (N0 * (inner ℝ ξ (y - xc) + c))))) • perpGrad F0 y ∧
    ‖vOfPsi g (fun z ↦ A * Real.cos (N0 * (inner ℝ ξ (z - xc) + c)) * F0 z) y‖ ≤
      |g.rad y|⁻¹ * (|A| * |N0| * |Real.sin (N0 * (inner ℝ ξ (y - xc) + c))| * |F0 y| * ‖ξ‖ +
        |A| * ‖perpGrad F0 y‖) := by
  have hJ : Frame.rotJ ξ = -(ξ 1) • e 0 + (ξ 0) • e 1 := by
    ext j; fin_cases j <;> simp [Frame.rotJ, e]
  have hval : vOfPsi g (fun z ↦ A * Real.cos (N0 * (inner ℝ ξ (z - xc) + c)) * F0 z) y =
      ((g.rad y)⁻¹ * (A * N0 * Real.sin (N0 * (inner ℝ ξ (y - xc) + c)) * F0 y)) • Frame.rotJ ξ
        + (-((g.rad y)⁻¹ * (A * Real.cos (N0 * (inner ℝ ξ (y - xc) + c))))) • perpGrad F0 y := by
    change -((Ring3D.rr g.r₀ y)⁻¹) • perpGrad _ y = _
    have hr : Ring3D.rr g.r₀ y = g.rad y := rfl
    rw [hr, hJ]
    unfold perpGrad
    rw [row11_Lnode0_ring_aux_pd A N0 c ξ xc F0 hF y 0,
        row11_Lnode0_ring_aux_pd A N0 c ξ xc F0 hF y 1]
    module
  refine ⟨hval, ?_⟩
  rw [hval]
  have hnJ : ‖Frame.rotJ ξ‖ = ‖ξ‖ := by rw [(Frame.rotJ_eq_Jrot ξ).1]; exact (Kker_norm_aux 1 ξ).2
  have hcos : |Real.cos (N0 * (inner ℝ ξ (y - xc) + c))| ≤ 1 := Real.abs_cos_le_one _
  calc ‖((g.rad y)⁻¹ * (A * N0 * Real.sin (N0 * (inner ℝ ξ (y - xc) + c)) * F0 y)) • Frame.rotJ ξ
          + (-((g.rad y)⁻¹ * (A * Real.cos (N0 * (inner ℝ ξ (y - xc) + c))))) • perpGrad F0 y‖
      ≤ ‖((g.rad y)⁻¹ * (A * N0 * Real.sin (N0 * (inner ℝ ξ (y - xc) + c)) * F0 y)) • Frame.rotJ ξ‖
          + ‖(-((g.rad y)⁻¹ * (A * Real.cos (N0 * (inner ℝ ξ (y - xc) + c))))) • perpGrad F0 y‖ :=
            norm_add_le _ _
    _ = |g.rad y|⁻¹ * (|A| * |N0| * |Real.sin (N0 * (inner ℝ ξ (y - xc) + c))| * |F0 y|) * ‖ξ‖
          + |g.rad y|⁻¹ * (|A| * |Real.cos (N0 * (inner ℝ ξ (y - xc) + c))|) * ‖perpGrad F0 y‖ := by
        rw [norm_smul, norm_smul, hnJ, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg, abs_mul,
            abs_mul, abs_mul,
          abs_mul, abs_mul, abs_mul, abs_inv]
    _ ≤ |g.rad y|⁻¹ * (|A| * |N0| * |Real.sin (N0 * (inner ℝ ξ (y - xc) + c))| * |F0 y|) * ‖ξ‖
          + |g.rad y|⁻¹ * (|A| * 1) * ‖perpGrad F0 y‖ := by gcongr
    _ = |g.rad y|⁻¹ * (|A| * |N0| * |Real.sin (N0 * (inner ℝ ξ (y - xc) + c))| * |F0 y| * ‖ξ‖ +
        |A| * ‖perpGrad F0 y‖) := by ring

/-- The frame vector `frameE2 θ` has derivative `J frameE2 θ`, and `J` is skew with `⟪v, Jv⟫ =
0`. -/
theorem row11_Lnode0_ring_aux_rotJ (θ : ℝ) (u v : R2) :
    HasDerivAt (fun θ ↦ Layer.frameE2 θ) (Frame.rotJ (Layer.frameE2 θ)) θ ∧
      inner ℝ u (Frame.rotJ v) = -inner ℝ (Frame.rotJ u) v ∧ inner ℝ v (Frame.rotJ v) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · have hJ : Frame.rotJ (Layer.frameE2 θ) = (-Real.cos θ) • e 0 + (-Real.sin θ) • e 1 := by
      ext j; fin_cases j <;> simp [Frame.rotJ, Layer.frameE2, e]
    rw [hJ]
    unfold Layer.frameE2
    exact ((Real.hasDerivAt_sin θ).neg.smul_const (e 0)).add
        ((Real.hasDerivAt_cos θ).smul_const (e 1))
  · simp [Frame.rotJ, PiLp.inner_apply, Fin.sum_univ_two]
  · simp [Frame.rotJ, PiLp.inner_apply, Fin.sum_univ_two]; ring

/-- A function whose derivative at `x` is a multiple of `⟪x, ·⟫` has rotated gradient orthogonal to
`x`. -/
private theorem row11_Lnode0_ring_aux_radial_of_fderiv (Hf : R2 → ℝ) (x : R2) (κ : ℝ)
    (hL : fderiv ℝ Hf x = κ • innerSL ℝ x) : inner ℝ x (perpGrad Hf x) = 0 := by
  have hpd : ∀ j : Fin 2, pd j Hf x = κ * x j := by
    intro j
    unfold pd
    rw [hL, smul_apply, innerSL_apply_apply, smul_eq_mul]
    unfold e; rw [EuclideanSpace.inner_single_right]; simp
  unfold perpGrad
  rw [hpd 0, hpd 1]
  simp [e, PiLp.inner_apply, Fin.sum_univ_two]
  ring

/-- The steering stream function is differentiable and its rotated gradient is orthogonal to the
position, so the steering flow is a rotation. -/
private theorem row11_Lnode0_ring_aux_steerH (η : ℝ → ℝ) (hη : ReducedSystem.SteerCutoff η) (R₀ : ℝ)
    (hR : 0 < R₀) :
    Differentiable ℝ (ReducedSystem.steerH η R₀) ∧
    ∀ x : R2, inner ℝ x (perpGrad (ReducedSystem.steerH η R₀) x) = 0 := by
  have hH : ReducedSystem.steerH η R₀ = fun z : R2 ↦ η (‖z‖ * R₀⁻¹) * ‖z‖ ^ 2 * 2⁻¹ := by rfl
  have hder : ∀ x : R2, x ≠ 0 →
      ∃ κ : ℝ, HasFDerivAt (ReducedSystem.steerH η R₀) (κ • innerSL ℝ x) x := by
    intro x hx
    have hn2 : HasFDerivAt (fun z : R2 ↦ ‖z‖ ^ 2) ((2 : ℝ) • innerSL ℝ x) x := by
      have h := (hasStrictFDerivAt_norm_sq x).hasFDerivAt
      rwa [← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_ofNat] at h
    have hsq : (fun z : R2 ↦ Real.sqrt (‖z‖ ^ 2)) = fun z ↦ ‖z‖ := by norm_num
    have hN : HasFDerivAt (fun z : R2 ↦ ‖z‖)
        ((1 / (2 * Real.sqrt (‖x‖ ^ 2))) • ((2 : ℝ) • innerSL ℝ x)) x := by
      have h := hn2.sqrt (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))
      rwa [hsq] at h
    have hη1 : HasFDerivAt (fun z : R2 ↦ η (‖z‖ * R₀⁻¹))
        (deriv η (‖x‖ * R₀⁻¹) • (R₀⁻¹ •
          ((1 / (2 * Real.sqrt (‖x‖ ^ 2))) • ((2 : ℝ) • innerSL ℝ x)))) x :=
      ((hη.smooth.differentiable (by simp)) _).hasDerivAt.comp_hasFDerivAt x (hN.mul_const R₀⁻¹)
    have hprod := (hη1.mul hn2).mul_const (2⁻¹ : ℝ)
    refine ⟨2⁻¹ * (η (‖x‖ * R₀⁻¹) * 2 +
        ‖x‖ ^ 2 * (deriv η (‖x‖ * R₀⁻¹) * (R₀⁻¹ * ((1 / (2 * Real.sqrt (‖x‖ ^ 2))) * 2)))), ?_⟩
    rw [hH]
    refine hprod.congr_fderiv ?_
    simp only [smul_smul, smul_add]
    module
  have h0 : HasFDerivAt (ReducedSystem.steerH η R₀)
      ((2⁻¹ : ℝ) • ((2 : ℝ) • innerSL ℝ (0 : R2))) 0 := by
    have hev : ReducedSystem.steerH η R₀ =ᶠ[𝓝 (0 : R2)] fun z ↦ ‖z‖ ^ 2 * 2⁻¹ := by
      have hopen : IsOpen {z : R2 | ‖z‖ < R₀ / 2} := isOpen_lt continuous_norm continuous_const
      have h0 : (0 : R2) ∈ {z : R2 | ‖z‖ < R₀ / 2} := by
        simp only [mem_ofPred_eq, norm_zero, Nat.ofNat_pos, div_pos_iff_of_pos_right]; positivity
      filter_upwards [hopen.mem_nhds h0] with z hz
      have hz' : |‖z‖ / R₀| ≤ 1 / 2 := by
        rw [abs_of_nonneg (div_nonneg (norm_nonneg _) hR.le), div_le_iff₀ hR]
        linarith
      change η (‖z‖ / R₀) * ‖z‖ ^ 2 / 2 = ‖z‖ ^ 2 * 2⁻¹
      rw [hη.one_on _ hz', one_mul, div_eq_mul_inv]
    have hn2 : HasFDerivAt (fun z : R2 ↦ ‖z‖ ^ 2) ((2 : ℝ) • innerSL ℝ (0 : R2)) 0 := by
      have h := (hasStrictFDerivAt_norm_sq (0 : R2)).hasFDerivAt
      rwa [← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_ofNat] at h
    exact (hn2.mul_const (2⁻¹ : ℝ)).congr_of_eventuallyEq hev
  refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
  · by_cases hx : x = 0
    · subst hx; exact h0.differentiableAt
    · obtain ⟨κ, hκ⟩ := hder x hx; exact hκ.differentiableAt
  · by_cases hx : x = 0
    · subst hx; simp
    · obtain ⟨κ, hκ⟩ := hder x hx
      exact row11_Lnode0_ring_aux_radial_of_fderiv _ x κ hκ.fderiv

/-- The ring steering velocity at `y` is orthogonal to `y - x_c`. -/
private theorem row11_Lnode0_ring_aux_vSt_perp (g : RingGeom) (η : ℝ → ℝ)
    (hη : ReducedSystem.SteerCutoff η)
    (xc : ℝ → R2) (ψ : ℝ → ℝ)
    (t : ℝ) (y : R2) : inner ℝ (y - xc t) (ReducedSystem.vSt g η xc ψ t y) = 0 := by
  obtain ⟨hHd, hrad⟩ := row11_Lnode0_ring_aux_steerH η hη g.R₀ g.R₀_pos
  have hpd : ∀ j : Fin 2, pd j (ReducedSystem.PsiSt g η xc ψ t) y =
      (-(deriv ψ t) * g.rc xc t) * pd j (ReducedSystem.steerH η g.R₀) (y - xc t) := by
    intro j
    have hP : ReducedSystem.PsiSt g η xc ψ t = fun z ↦
        (-(deriv ψ t) * g.rc xc t) * ReducedSystem.steerH η g.R₀ (z - xc t) := by
      rfl
    have hd : HasFDerivAt (fun z : R2 ↦ ReducedSystem.steerH η g.R₀ (z - xc t))
        (fderiv ℝ (ReducedSystem.steerH η g.R₀) (y - xc t)) y := by
      have h := (hHd (y - xc t)).hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const (xc t))
      rwa [ContinuousLinearMap.comp_id] at h
    rw [hP]
    unfold pd
    rw [(hd.const_mul _).fderiv]
    rfl
  have hgrad : perpGrad (ReducedSystem.PsiSt g η xc ψ t) y =
      (-(deriv ψ t) * g.rc xc t) • perpGrad (ReducedSystem.steerH η g.R₀) (y - xc t) := by
    unfold perpGrad
    rw [hpd 0, hpd 1, smul_add, smul_smul, smul_smul, neg_mul_eq_mul_neg]
  change inner ℝ (y - xc t)
      (-((Ring3D.rr g.r₀ y)⁻¹) • perpGrad (ReducedSystem.PsiSt g η xc ψ t) y) = 0
  rw [hgrad, smul_smul, inner_smul_right, hrad (y - xc t), mul_zero]

/-- A path with integrable speed has integrable derivative and moves by at most `∫ ‖c'‖`. -/
private theorem row11_Lnode0_ring_s_cyl_0_aux_integrable (c c' : ℝ → R2) (s : ℝ) (hs : 0 ≤ s)
    (hc : ∀ u ∈ Icc 0 s, HasDerivWithinAt c (c' u) (Icc 0 s) u)
    (hci : IntervalIntegrable (fun u ↦ ‖c' u‖) MeasureTheory.volume 0 s) :
    IntervalIntegrable c' MeasureTheory.volume 0 s ∧
      ∀ u ∈ Icc 0 s, ‖c u - c 0‖ ≤ ∫ v in (0 : ℝ)..u, ‖c' v‖ := by
  have hder : ∀ u ∈ Ioo 0 s, HasDerivAt c (c' u) u := fun u hu ↦
    (hc u (Ioo_subset_Icc_self hu)).hasDerivAt (Icc_mem_nhds hu.1 hu.2)
  have hae : c' =ᵐ[volume.restrict (uIoc 0 s)] deriv c := by
    rw [uIoc_of_le hs, Measure.restrict_congr_set (μ := volume)
        (Ioo_ae_eq_Ioc (a := (0 : ℝ)) (b := s)).symm]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    exact (hder u hu).deriv.symm
  have hmeas : AEStronglyMeasurable c' (volume.restrict (uIoc 0 s)) :=
    (aestronglyMeasurable_deriv c _).congr hae.symm
  have hint : IntervalIntegrable c' volume 0 s :=
    (IntervalIntegrable.intervalIntegrable_norm_iff hmeas).mp hci
  have hcont : ContinuousOn c (Icc 0 s) := fun u hu ↦ (hc u hu).continuousWithinAt
  refine ⟨hint, fun u hu ↦ ?_⟩
  have hsub : uIcc 0 u ⊆ uIcc 0 s := by
    rw [uIcc_of_le hu.1, uIcc_of_le hs]; exact Icc_subset_Icc_right hu.2
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hu.1
    (hcont.mono (Icc_subset_Icc_right hu.2))
    (fun x hx ↦ (hder x ⟨hx.1, hx.2.trans_le hu.2⟩).hasDerivWithinAt) (hint.mono_set hsub)
  rw [← hftc]
  exact intervalIntegral.norm_integral_le_integral_norm hu.1

/-- If the base node starts at the centre, its distance from the centre is at most the distance
travelled by the centre, `∫ ‖ẋ_c‖`. -/
private theorem row11_Lnode0_exc_ring_s_ba_1_aux_dist_sharp (n c n' c' : ℝ → R2)
    (s : ℝ) (hs : 0 ≤ s)
    (hn : ∀ u ∈ Icc 0 s, HasDerivWithinAt n (n' u) (Icc 0 s) u)
    (hc : ∀ u ∈ Icc 0 s, HasDerivWithinAt c (c' u) (Icc 0 s) u)
    (hperp : ∀ u ∈ Icc 0 s, inner ℝ (n u - c u) (n' u) = 0)
    (hci : IntervalIntegrable c' MeasureTheory.volume 0 s) (h0 : n 0 = c 0) :
    ∀ u ∈ Icc 0 s, ‖n u - c u‖ ≤ ∫ v in (0 : ℝ)..u, ‖c' v‖ := by
  intro u hu
  have hd : ∀ v ∈ Icc 0 s, HasDerivWithinAt (fun w ↦ n w - c w) (n' v - c' v) (Icc 0 s) v :=
    fun v hv ↦ (hn v hv).sub (hc v hv)
  have hφ : ∀ v ∈ Icc 0 s, HasDerivWithinAt (fun w ↦ ‖n w - c w‖ ^ 2)
      (-2 * inner ℝ (n v - c v) (c' v)) (Icc 0 s) v := by
    intro v hv
    have e : 2 * inner ℝ (n v - c v) (n' v - c' v) = -2 * inner ℝ (n v - c v) (c' v) := by
      rw [inner_sub_right, hperp v hv]; ring
    exact e ▸ (hd v hv).norm_sq
  have hcontd : ContinuousOn (fun w ↦ n w - c w) (Icc 0 s) :=
    fun v hv ↦ (hd v hv).continuousWithinAt
  have hsub_u : uIcc 0 u ⊆ uIcc 0 s := by
    rw [uIcc_of_le hu.1, uIcc_of_le hs]; exact Icc_subset_Icc_right hu.2
  have hci_u : IntervalIntegrable c' volume 0 u := hci.mono_set hsub_u
  have hnorm_u : IntervalIntegrable (fun v ↦ ‖c' v‖) volume 0 u := hci_u.norm
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hrad : ∀ v, 0 < ‖n v - c v‖ ^ 2 + ε ^ 2 := fun v ↦ by positivity
  have hgpos : ∀ v, 0 < Real.sqrt (‖n v - c v‖ ^ 2 + ε ^ 2) := fun v ↦ Real.sqrt_pos.2 (hrad v)
  have hg_ge : ∀ v, ‖n v - c v‖ ≤ Real.sqrt (‖n v - c v‖ ^ 2 + ε ^ 2) := fun v ↦ by
    refine Real.le_sqrt_of_sq_le ?_
    nlinarith [sq_nonneg ε]
  have hg0 : Real.sqrt (‖n 0 - c 0‖ ^ 2 + ε ^ 2) = ε := by cas
  have hg' : ∀ v ∈ Icc 0 s, HasDerivWithinAt (fun w ↦ Real.sqrt (‖n w - c w‖ ^ 2 + ε ^ 2))
      ((-2 * inner ℝ (n v - c v) (c' v)) / (2 * Real.sqrt (‖n v - c v‖ ^ 2 + ε ^ 2)))
        (Icc 0 s) v := by
    intro v hv
    exact ((hφ v hv).add_const (ε ^ 2)).sqrt (hrad v).ne'
  have hcontg : ContinuousOn (fun w ↦ Real.sqrt (‖n w - c w‖ ^ 2 + ε ^ 2)) (Icc 0 s) :=
    fun v hv ↦ (hg' v hv).continuousWithinAt
  have hbound : ∀ v ∈ Icc 0 s,
      ‖(-2 * inner ℝ (n v - c v) (c' v)) / (2 * Real.sqrt (‖n v - c v‖ ^ 2 + ε ^ 2))‖ ≤ ‖c' v‖ := by
    intro v _
    have h2g : 0 < 2 * Real.sqrt (‖n v - c v‖ ^ 2 + ε ^ 2) := by linarith [hgpos v]
    rw [Real.norm_eq_abs, abs_div, abs_of_pos h2g, div_le_iff₀ h2g, abs_mul, abs_neg, abs_two]
    have hi := abs_real_inner_le_norm (n v - c v) (c' v)
    have hwg := hg_ge v
    nlinarith [norm_nonneg (c' v), abs_nonneg (inner ℝ (n v - c v) (c' v))]
  have hg'int : IntervalIntegrable
      (fun v ↦ (-2 * inner ℝ (n v - c v) (c' v)) / (2 * Real.sqrt (‖n v - c v‖ ^ 2 + ε ^ 2)))
        volume 0 u := by
    refine hnorm_u.mono_fun' ?_ ?_
    · have hmeas_d : AEStronglyMeasurable (fun w ↦ n w - c w) (volume.restrict (uIoc 0 u)) := by
        rw [uIoc_of_le hu.1]
        exact (hcontd.mono (Ioc_subset_Icc_self.trans
            (Icc_subset_Icc_right hu.2))).aestronglyMeasurable
          measurableSet_Ioc
      have hmeas_c : AEStronglyMeasurable c' (volume.restrict (uIoc 0 u)) :=
        hci_u.def'.aestronglyMeasurable
      have hnum : AEStronglyMeasurable (fun v ↦ -2 * inner ℝ (n v - c v) (c' v))
          (volume.restrict (uIoc 0 u)) :=
        (hmeas_d.inner (𝕜 := ℝ) hmeas_c).const_mul (-2)
      have hden : AEStronglyMeasurable (fun v ↦ (2 * Real.sqrt (‖n v - c v‖ ^ 2 + ε ^ 2))⁻¹)
          (volume.restrict (uIoc 0 u)) := by fun_prop
      have e :
          (fun v ↦ (-2 * inner ℝ (n v - c v) (c' v)) / (2 * Real.sqrt (‖n v - c v‖ ^ 2 + ε ^ 2))) =
          fun v ↦ (-2 * inner ℝ (n v - c v) (c' v)) *
            (2 * Real.sqrt (‖n v - c v‖ ^ 2 + ε ^ 2))⁻¹ := by
        rfl
      rw [e]; exact hnum.mul hden
    · rw [uIoc_of_le hu.1]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
      exact hbound v ⟨hv.1.le, hv.2.trans hu.2⟩
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hu.1
    (hcontg.mono (Icc_subset_Icc_right hu.2))
    (fun x hx ↦ ((hg' x ⟨hx.1.le, hx.2.le.trans hu.2⟩).hasDerivAt
      (Icc_mem_nhds hx.1 (hx.2.trans_le hu.2))).hasDerivWithinAt) hg'int
  have hmono : ∫ v in (0 : ℝ)..u,
      (-2 * inner ℝ (n v - c v) (c' v)) / (2 * Real.sqrt (‖n v - c v‖ ^ 2 + ε ^ 2)) ≤
      ∫ v in (0 : ℝ)..u, ‖c' v‖ :=
    intervalIntegral.integral_mono_on hu.1 hg'int hnorm_u fun v hv ↦
      (Real.le_norm_self _).trans (hbound v ⟨hv.1, hv.2.trans hu.2⟩)
  rw [hg0] at hftc
  calc ‖n u - c u‖ ≤ Real.sqrt (‖n u - c u‖ ^ 2 + ε ^ 2) := hg_ge u
    _ = (Real.sqrt (‖n u - c u‖ ^ 2 + ε ^ 2) - ε) + ε := by ring
    _ = (∫ v in (0 : ℝ)..u, (-2 * inner ℝ (n v - c v) (c' v)) /
        (2 * Real.sqrt (‖n v - c v‖ ^ 2 + ε ^ 2))) + ε := by
        linarith
    _ ≤ (∫ v in (0 : ℝ)..u, ‖c' v‖) + ε := by linarith

/-- `|1 - (r₀ + a)/((r₀ + a) + x₁)| ≤ 2|x₁|/r₀` when `|a| + |x₁| ≤ r₀/2`. -/
private theorem row11_Lnode0_ring_s_cyl_0_aux_ratio (r0 a x1 : ℝ) (hr0 : 0 < r0)
    (h : |a| + |x1| ≤ r0 / 2) :
    |1 - (r0 + a) / ((r0 + a) + x1)| ≤ 2 * |x1| / r0 := by
  have ha := neg_abs_le a
  have hx := neg_abs_le x1
  have hD : r0 / 2 ≤ (r0 + a) + x1 := by linarith
  have hDpos : 0 < (r0 + a) + x1 := by linarith
  have hDne : (r0 + a) + x1 ≠ 0 := hDpos.ne'
  have e : 1 - (r0 + a) / ((r0 + a) + x1) = x1 / ((r0 + a) + x1) := by grind
  rw [e, abs_div, abs_of_pos hDpos]
  calc |x1| / (r0 + a + x1) ≤ |x1| / (r0 / 2) := div_le_div_of_nonneg_left (abs_nonneg _)
        (by positivity) hD
    _ = 2 * |x1| / r0 := by ring

/-- For large `N`, `log N ≥ L₀`, `log N ≥ 1` and `N^(-2+2/80) (log N)^a ≤ ε`. -/
private theorem row11_Lnode0_ring_s_cyl_0_aux_thr (a ε L0 : ℝ) (hε : 0 < ε) :
    ∃ N0 : ℝ, ∀ N : ℝ, N0 ≤ N → L0 ≤ Real.log N ∧ 1 ≤ Real.log N ∧
      N ^ (-2 + 2 * (1/80 : ℝ)) * Real.log N ^ a ≤ ε := by
  have h1 : ∀ᶠ N : ℝ in atTop, L0 ≤ Real.log N := Real.tendsto_log_atTop.eventually_ge_atTop L0
  have h2 : ∀ᶠ N : ℝ in atTop, 1 ≤ Real.log N := Real.tendsto_log_atTop.eventually_ge_atTop 1
  have hlo :=
    (isLittleO_log_rpow_rpow_atTop a (by norm_num : (0 : ℝ) < 79 / 40)).tendsto_div_nhds_zero
  have h3 : ∀ᶠ N : ℝ in atTop, Real.log N ^ a / N ^ (79 / 40 : ℝ) ≤ ε := hlo.eventually_le_const hε
  have h4 : ∀ᶠ N : ℝ in atTop, 0 < N := eventually_gt_atTop 0
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp (((h1.and h2).and h3).and h4)
  refine ⟨N0, fun N hN ↦ ?_⟩
  obtain ⟨⟨⟨hL, h1'⟩, h3'⟩, hpos⟩ := hN0 N hN
  refine ⟨hL, h1', ?_⟩
  have e : N ^ (-2 + 2 * (1/80 : ℝ)) * Real.log N ^ a = Real.log N ^ a / N ^ (79 / 40 : ℝ) := by
    rw [show (-2 + 2 * (1/80 : ℝ)) = -(79 / 40 : ℝ) by norm_num,
        Real.rpow_neg hpos.le, inv_mul_eq_div]
  rw [e]
  exact h3'

/-- Where the profile is 1, its rescaling `f(x/ℓ)` is 1 with zero derivative and zero rotated
gradient. -/
theorem row11_Lnode0_ring_s_cyl_0_aux_flat (f : R2 → ℝ) (ℓ ρ : ℝ) (hℓ : 0 < ℓ)
    (hf1 : ∀ y : R2, ‖y‖ ≤ ρ → f y = 1)
    (y : R2) (hy : ‖y‖ < ρ * ℓ) :
    (fun z : R2 ↦ f (ℓ⁻¹ • z)) y = 1 ∧ fderiv ℝ (fun z : R2 ↦ f (ℓ⁻¹ • z)) y = 0 ∧
      perpGrad (fun z : R2 ↦ f (ℓ⁻¹ • z)) y = 0 := by
  have hball : ∀ z : R2, ‖z‖ < ρ * ℓ → f (ℓ⁻¹ • z) = 1 := by
    intro z hz
    apply hf1
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hℓ, inv_mul_le_iff₀ hℓ]
    linarith [mul_comm ρ ℓ]
  have hev : (fun z : R2 ↦ f (ℓ⁻¹ • z)) =ᶠ[𝓝 y] fun _ ↦ (1 : ℝ) :=
    Filter.eventuallyEq_of_mem ((isOpen_lt continuous_norm continuous_const).mem_nhds hy)
      fun z hz ↦ hball z hz
  have hfd : fderiv ℝ (fun z : R2 ↦ f (ℓ⁻¹ • z)) y = 0 := by
    rw [hev.fderiv_eq, fderiv_const_apply]
  refine ⟨hball y hy, hfd, ?_⟩
  simp [perpGrad, pd, hfd]

/-- Frame facts: `frameE2` has derivative `J frameE2`, unit length, `J` is an isometry and skew. -/
theorem row11_Lnode0_ring_s_cyl_0_aux_frame (θ : ℝ) (v w : R2) :
    HasDerivAt Layer.frameE2 (Frame.rotJ (Layer.frameE2 θ)) θ ∧ ‖Layer.frameE2 θ‖ = 1 ∧
    ‖Frame.rotJ v‖ = ‖v‖ ∧
      inner ℝ v (Frame.rotJ w) = -inner ℝ (Frame.rotJ v) w := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hJ : Frame.rotJ (Layer.frameE2 θ) = (-Real.cos θ) • e 0 + (-Real.sin θ) • e 1 := by
      ext j; fin_cases j <;> simp [Frame.rotJ, Layer.frameE2, e]
    rw [hJ]
    change HasDerivAt (fun ψ ↦ (-(Real.sin ψ)) • e 0 + (Real.cos ψ) • e 1) _ θ
    exact ((Real.hasDerivAt_sin θ).neg.smul_const (e 0)).add
        ((Real.hasDerivAt_cos θ).smul_const (e 1))
  · have h2 : ‖Layer.frameE2 θ‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Layer.frameE2, e, Fin.sum_univ_two]
    nlinarith [norm_nonneg (Layer.frameE2 θ)]
  · rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    simp [Frame.rotJ, Fin.sum_univ_two, add_comm]
  · simp [Frame.rotJ, PiLp.inner_apply, Fin.sum_univ_two]

/-- Phase offset of the base node: `|⟪e₂(ψ), x₀ - x_c⟫ + ∫ ⟪e₂(ψ), ẋ_c⟫|` grows at most like `B u`
when the radial factor error times the offset is at most `B`. -/
private theorem row11_Lnode0_ring_s_cyl_0_aux_phase (ψ : ℝ → ℝ) (n c n' c' : ℝ → R2)
    (ρf : ℝ → ℝ) (s B : ℝ)
    (hs : 0 ≤ s)
    (hψ : ∀ u ∈ Icc 0 s, HasDerivWithinAt ψ (deriv ψ u) (Icc 0 s) u)
    (hψ1 : ∀ u ∈ Icc 0 s, |deriv ψ u| ≤ 1)
    (hn : ∀ u ∈ Icc 0 s, HasDerivWithinAt n (n' u) (Icc 0 s) u)
    (hc : ∀ u ∈ Icc 0 s, HasDerivWithinAt c (c' u) (Icc 0 s) u)
    (hrot : ∀ u ∈ Icc 0 s, n' u = (deriv ψ u * ρf u) • Frame.rotJ (n u - c u))
    (hρ : ContinuousOn ρf (Icc 0 s))
    (hci : IntervalIntegrable c' MeasureTheory.volume 0 s)
    (hsmall : ∀ u ∈ Icc 0 s, |1 - ρf u| * ‖n u - c u‖ ≤ B) (h0 : n 0 = c 0) :
    ∀ u ∈ Icc 0 s, |inner ℝ (Layer.frameE2 (ψ u)) (n u - c u) +
      ∫ v in (0 : ℝ)..u, inner ℝ (Layer.frameE2 (ψ v)) (c' v)| ≤ B * u := by
  intro u hu
  have hfr := row11_Lnode0_ring_s_cyl_0_aux_frame
  have he : ∀ v ∈ Icc 0 s, HasDerivWithinAt (fun w ↦ Layer.frameE2 (ψ w))
      (deriv ψ v • Frame.rotJ (Layer.frameE2 (ψ v))) (Icc 0 s) v := fun v hv ↦
    (hfr (ψ v) 0 0).1.scomp_hasDerivWithinAt v (hψ v hv)
  have hd : ∀ v ∈ Icc 0 s, HasDerivWithinAt (fun w ↦ n w - c w) (n' v - c' v) (Icc 0 s) v :=
    fun v hv ↦ (hn v hv).sub (hc v hv)
  have hY : ∀ v ∈ Icc 0 s, HasDerivWithinAt (fun w ↦ inner ℝ (Layer.frameE2 (ψ w)) (n w - c w))
      (deriv ψ v * (1 - ρf v) * inner ℝ (Frame.rotJ (Layer.frameE2 (ψ v))) (n v - c v) -
        inner ℝ (Layer.frameE2 (ψ v)) (c' v)) (Icc 0 s) v := by
    intro v hv
    have h := (he v hv).inner (𝕜 := ℝ) (hd v hv)
    refine h.congr_deriv ?_
    rw [hrot v hv, inner_sub_right, real_inner_smul_right, real_inner_smul_left,
      (hfr 0 (Layer.frameE2 (ψ v)) (n v - c v)).2.2.2]
    ring
  have hψc : ContinuousOn ψ (Icc 0 s) := fun v hv ↦ (hψ v hv).continuousWithinAt
  have hfc : Continuous Layer.frameE2 := continuous_iff_continuousAt.2 fun θ ↦
      (hfr θ 0 0).1.continuousAt
  have hec : ContinuousOn (fun w ↦ Layer.frameE2 (ψ w)) (Icc 0 s) := hfc.comp_continuousOn hψc
  have hJc : Continuous Frame.rotJ := by
    have : Frame.rotJ = fun ξ : R2 ↦ (-(ξ 1)) • e 0 + (ξ 0) • e 1 := by
      funext ξ; ext j; fin_cases j <;> simp [Frame.rotJ, e]
    rw [this]
    fun_prop
  have hdc : ContinuousOn (fun w ↦ n w - c w) (Icc 0 s) := fun v hv ↦ (hd v hv).continuousWithinAt
  have hYc : ContinuousOn (fun w ↦ inner ℝ (Layer.frameE2 (ψ w)) (n w - c w)) (Icc 0 s) :=
    hec.inner hdc
  have hsub_u : uIcc 0 u ⊆ uIcc 0 s := by
    rw [uIcc_of_le hu.1, uIcc_of_le hs]; exact Icc_subset_Icc_right hu.2
  have hIoc : Ioc 0 u ⊆ Icc 0 s := Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hu.2)
  have hci_u : IntervalIntegrable c' volume 0 u := hci.mono_set hsub_u
  have hb1 : ∀ v ∈ Icc 0 s,
      ‖deriv ψ v * (1 - ρf v) * inner ℝ (Frame.rotJ (Layer.frameE2 (ψ v))) (n v - c v)‖ ≤ B := by
    intro v hv
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have h1 : |inner ℝ (Frame.rotJ (Layer.frameE2 (ψ v))) (n v - c v)| ≤ ‖n v - c v‖ := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [(hfr 0 (Layer.frameE2 (ψ v)) 0).2.2.1, (hfr (ψ v) 0 0).2.1, one_mul]
    calc |deriv ψ v| * |1 - ρf v| * |inner ℝ (Frame.rotJ (Layer.frameE2 (ψ v))) (n v - c v)|
        ≤ 1 * |1 - ρf v| * ‖n v - c v‖ :=
          mul_le_mul (mul_le_mul_of_nonneg_right (hψ1 v hv) (abs_nonneg _)) h1 (abs_nonneg _)
            (by positivity)
      _ = |1 - ρf v| * ‖n v - c v‖ := by ring
      _ ≤ B := hsmall v hv
  have hint1 : IntervalIntegrable
      (fun v ↦ deriv ψ v * (1 - ρf v) * inner ℝ (Frame.rotJ (Layer.frameE2 (ψ v))) (n v - c v))
        volume 0 u := by
    refine (intervalIntegrable_const (c := B)).mono_fun' ?_ ?_
    · rw [uIoc_of_le hu.1]
      refine (((measurable_deriv ψ).aestronglyMeasurable).mul
        ((continuousOn_const.sub hρ).mono hIoc |>.aestronglyMeasurable measurableSet_Ioc)).mul ?_
      exact ((hJc.comp_continuousOn hec).inner hdc).mono hIoc |>.aestronglyMeasurable
          measurableSet_Ioc
    · rw [uIoc_of_le hu.1]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
      exact hb1 v (hIoc hv)
  have hint2 : IntervalIntegrable (fun v ↦ inner ℝ (Layer.frameE2 (ψ v)) (c' v)) volume 0 u := by
    refine hci_u.norm.mono_fun' ?_ ?_
    · rw [uIoc_of_le hu.1]
      exact ((hec.mono hIoc).aestronglyMeasurable measurableSet_Ioc).inner (𝕜 := ℝ)
        (by have h := hci_u.def'.aestronglyMeasurable; rwa [uIoc_of_le hu.1] at h)
    · filter_upwards with v
      rw [Real.norm_eq_abs]
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [(hfr (ψ v) 0 0).2.1, one_mul]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hu.1
    (hYc.mono (Icc_subset_Icc_right hu.2))
    (fun x hx ↦ ((hY x ⟨hx.1.le, hx.2.le.trans hu.2⟩).hasDerivAt
      (Icc_mem_nhds hx.1 (hx.2.trans_le hu.2))).hasDerivWithinAt) (hint1.sub hint2)
  rw [intervalIntegral.integral_sub hint1 hint2, h0, sub_self, inner_zero_right, sub_zero] at hftc
  have hval : inner ℝ (Layer.frameE2 (ψ u)) (n u - c u) + ∫ v in (0 : ℝ)..u,
      inner ℝ (Layer.frameE2 (ψ v)) (c' v) =
      ∫ v in (0 : ℝ)..u, deriv ψ v * (1 - ρf v) * inner ℝ (Frame.rotJ (Layer.frameE2 (ψ v)))
        (n v - c v) := by
    linarith
  rw [hval]
  have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := u) (C := B)
    (f := fun v ↦ deriv ψ v * (1 - ρf v) * inner ℝ (Frame.rotJ (Layer.frameE2 (ψ v))) (n v - c v))
    (fun v hv ↦ hb1 v (hIoc (by rwa [uIoc_of_le hu.1] at hv)))
  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hu.1] at hbd
  exact hbd

/-- Functions that agree on `(0, s)` agree almost everywhere on `(0, u]`. -/
private theorem row11_Lnode0_ring_aux_ae {X : Type*} (f f' : ℝ → X) (s u : ℝ) (hu : u ∈ Icc 0 s)
    (h : ∀ v ∈ Ioo 0 s, f v = f' v) : ∀ᵐ v ∂(MeasureTheory.volume : Measure ℝ), v ∈ Set.uIoc 0 u →
    f v = f' v := by
  rw [MeasureTheory.ae_iff]
  refine MeasureTheory.measure_mono_null (fun v hv ↦ ?_) (MeasureTheory.measure_singleton s)
  simp only [Set.mem_ofPred_eq, Classical.not_imp] at hv
  obtain ⟨hv1, hv2⟩ := hv
  rw [Set.uIoc_of_le hu.1] at hv1
  by_contra hvs
  exact hv2 (h v ⟨hv1.1, lt_of_le_of_ne (hv1.2.trans hu.2) hvs⟩)

/-- Along a steered base run whose centre has moved at most `D`, the base node stays within `D` of
the centre and its velocity is at most `16 |Ω₀| D² s / r₀`. -/
private theorem row11_vNode0_le_of_dTot_le (g : RingGeom) (κc : ℝ) (Pr : Layer.Profiles)
    (b : RingBaseParams g)
    (η : ℝ → ℝ) (hη : ReducedSystem.SteerCutoff η) (ρ : ℝ) (hf1 : ∀ y : R2, ‖y‖ ≤ ρ → Pr.f y = 1)
    (T : Tower.TowerData g κc Pr) (Cg : ℝ → ℝ) (k : ℕ) (s : ℝ) (hs : 0 ≤ s) (hB : T.BaseOKRing Cg b)
    (hsteer : T.SteerAlongRun η s) (hkin : T.NodeKinematics k s)
    (hψ : ∀ u ∈ Icc 0 s, HasDerivWithinAt T.pl.ψ (deriv T.pl.ψ u) (Icc 0 s) u ∧
      |deriv T.pl.ψ u| ≤ 1)
    (hint : IntervalIntegrable (fun u ↦ ‖T.xcDot u‖) MeasureTheory.volume 0 s)
    (D : ℝ) (hdtot : ∀ u ∈ Icc 0 s, T.dTot 0 u ≤ D)
    (h3D : 3 * D ≤ g.r₀ / 2) (hcore : 2 * D ≤ g.R₀ / 2) (hflat : 3 * D < ρ * b.ell0) :
    (∀ u ∈ Icc 0 s, ‖T.node 0 u - T.xc u‖ ≤ D) ∧
      ∀ u ∈ Icc 0 s, ‖T.vNode 0 u‖ ≤ 16 * |T.pl.Om0 u| * D ^ 2 * s / g.r₀ := by
  have hr0 := g.r₀_pos
  have htIn0 : T.pl.tIn 0 = 0 := by
    change T.pl.t (0 - 1) = 0
    simpa using hB.t_zero
  obtain ⟨xd, hxc⟩ : ∃ xd : ℝ → R2, ∀ u ∈ Icc 0 s, HasDerivWithinAt T.xc (xd u) (Icc 0 s) u :=
    ⟨_, hkin.centre⟩
  have hagree : ∀ v ∈ Ioo 0 s, T.xcDot v = xd v := by
    intro v hv
    have h :=
      ((hxc v (Ioo_subset_Icc_self hv)).hasDerivAt (Icc_mem_nhds hv.1 hv.2)).hasDerivWithinAt
          (s := Ici 0)
    exact h.derivWithin (uniqueDiffOn_Ici 0 v hv.1.le)
  have hint' : IntervalIntegrable (fun u ↦ ‖xd u‖) MeasureTheory.volume 0 s := by
    rw [intervalIntegrable_iff] at hint ⊢
    refine hint.congr_fun_ae ?_
    change ∀ᵐ v ∂(MeasureTheory.volume.restrict (Set.uIoc 0 s)), ‖T.xcDot v‖ = ‖xd v‖
    rw [MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
    exact (row11_Lnode0_ring_aux_ae _ _ s s ⟨hs, le_rfl⟩ (fun v hv ↦ by rw [hagree v hv]))
  have hdTot : ∀ u ∈ Icc 0 s, ∫ v in (0 : ℝ)..u, ‖xd v‖ = T.dTot 0 u := by
    intro u hu
    unfold Tower.TowerData.dTot
    exact intervalIntegral.integral_congr_ae
        (row11_Lnode0_ring_aux_ae _ _ s u hu (fun v hv ↦ by rw [hagree v hv]))
  have hnd : ∀ u ∈ Icc 0 s, HasDerivWithinAt (T.node 0) (T.vSt u (T.node 0 u)) (Icc 0 s) u := by
    intro u hu
    have h := hkin.nodes 0 (by omega) u ⟨by rw [htIn0]; exact hu.1, hu.2⟩ hu.1
    have he : T.Vlt 0 u (T.nodeRel 0 u) = T.vSt u (T.node 0 u) := by
      simp [Tower.TowerData.Vlt, Tower.TowerData.vStS, Tower.TowerData.nodeRel]
    rw [he, htIn0] at h; exact h
  have hvst : ∀ u ∈ Icc 0 s, T.vSt u = ReducedSystem.vSt g η T.xc T.pl.ψ u :=
    fun u hu ↦ (hsteer.2 u hu).1
  have hperp : ∀ u ∈ Icc 0 s, inner ℝ (T.node 0 u - T.xc u) (T.vSt u (T.node 0 u)) = 0 := by
    intro u hu
    rw [hvst u hu]
    exact row11_Lnode0_ring_aux_vSt_perp g η hη T.xc T.pl.ψ u (T.node 0 u)
  have h00 : T.node 0 0 = T.xc 0 := by rw [hB.node_zero, hB.xc_zero]
  obtain ⟨hci, hxcd⟩ := row11_Lnode0_ring_s_cyl_0_aux_integrable T.xc xd s hs hxc hint'
  have hdist := row11_Lnode0_exc_ring_s_ba_1_aux_dist_sharp (T.node 0) T.xc (fun u ↦
      T.vSt u (T.node 0 u)) xd s hs
    hnd hxc hperp hci h00
  have hxcD : ∀ u ∈ Icc 0 s, ‖T.xc u‖ ≤ D := by
    intro u hu
    have h := hxcd u hu
    rw [hB.xc_zero, sub_zero, hdTot u hu] at h
    exact h.trans (hdtot u hu)
  have hdD1 : ∀ u ∈ Icc 0 s, ‖T.node 0 u - T.xc u‖ ≤ D := by grind
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hdD1 0 ⟨le_rfl, hs⟩)
  have hdD : ∀ u ∈ Icc 0 s, ‖T.node 0 u - T.xc u‖ ≤ 2 * D := fun u hu ↦ by linarith [hdD1 u hu, hD0]
  have hcoord : ∀ (x : R2) (j : Fin 2), |x j| ≤ ‖x‖ := fun x j ↦ by
    have h := PiLp.norm_apply_le x j
    rwa [Real.norm_eq_abs] at h
  obtain ⟨ρf, hρf⟩ : ∃ ρf : ℝ → ℝ, ρf = fun u ↦
      g.rc T.xc u / (g.rc T.xc u + (T.node 0 u - T.xc u) 1) := ⟨_, rfl⟩
  have hrot : ∀ u ∈ Icc 0 s, T.vSt u (T.node 0 u) =
      (deriv T.pl.ψ u * ρf u) • Frame.rotJ (T.node 0 u - T.xc u) := by
    intro u hu
    have h26 :=
      (ReducedSystem.vSt_eq_rotation_near_node g η hη T.xc T.pl.ψ u
          ((hxcD u hu).trans (by linarith))).1
        (T.node 0 u - T.xc u)
      ((hdD u hu).trans hcore)
    rw [add_sub_cancel] at h26
    rw [hvst u hu, hρf, h26]
  have hrc : ∀ u, g.rc T.xc u = g.r₀ + T.xc u 1 := fun u ↦ rfl
  have hden : ∀ u ∈ Icc 0 s, g.r₀ / 2 ≤ g.rc T.xc u + (T.node 0 u - T.xc u) 1 := by
    intro u hu
    have h1 := (hcoord (T.xc u) 1).trans (hxcD u hu)
    have h2 := (hcoord (T.node 0 u - T.xc u) 1).trans (hdD u hu)
    rw [hrc]; linarith [(abs_le.mp h1).1, (abs_le.mp h2).1, h3D]
  have hxcc : ContinuousOn T.xc (Icc 0 s) := fun u hu ↦ (hxc u hu).continuousWithinAt
  have hnc : ContinuousOn (T.node 0) (Icc 0 s) := fun u hu ↦ (hnd u hu).continuousWithinAt
  have hproj : Continuous (fun x : R2 ↦ x 1) := (EuclideanSpace.proj (1 : Fin 2)).continuous
  have hρc : ContinuousOn ρf (Icc 0 s) := by
    rw [hρf]
    have hrcc : ContinuousOn (fun u ↦ g.rc T.xc u) (Icc 0 s) := by
      have e1 : (fun u ↦ g.rc T.xc u) = fun u ↦ g.r₀ + T.xc u 1 := funext hrc
      rw [e1]; exact continuousOn_const.add (hproj.comp_continuousOn hxcc)
    exact hrcc.div (hrcc.add (hproj.comp_continuousOn (hnc.sub hxcc))) (fun u hu ↦ by
      linarith [hden u hu, hr0])
  have hsmall : ∀ u ∈ Icc 0 s, |1 - ρf u| * ‖T.node 0 u - T.xc u‖ ≤ 8 * D ^ 2 / g.r₀ := by
    intro u hu
    have h1 := (hcoord (T.xc u) 1).trans (hxcD u hu)
    have h2 := (hcoord (T.node 0 u - T.xc u) 1).trans (hdD u hu)
    have hrat := row11_Lnode0_ring_s_cyl_0_aux_ratio g.r₀ (T.xc u 1) ((T.node 0 u - T.xc u) 1)
        hr0 (by linarith)
    have e1 : ρf u = (g.r₀ + T.xc u 1) / ((g.r₀ + T.xc u 1) + (T.node 0 u - T.xc u) 1) := by
      simp only [hρf, hrc]
    rw [e1]
    calc |1 - (g.r₀ + T.xc u 1) / ((g.r₀ + T.xc u 1) + (T.node 0 u - T.xc u) 1)| *
          ‖T.node 0 u - T.xc u‖
        ≤ (2 * |(T.node 0 u - T.xc u) 1| / g.r₀) * (2 * D) :=
          mul_le_mul hrat (hdD u hu) (norm_nonneg _) (by positivity)
      _ ≤ (2 * (2 * D) / g.r₀) * (2 * D) := by gcongr
      _ = 8 * D ^ 2 / g.r₀ := by ring
  have hB8 : 0 ≤ 8 * D ^ 2 / g.r₀ := by positivity
  have hphase := row11_Lnode0_ring_s_cyl_0_aux_phase T.pl.ψ (T.node 0) T.xc (fun u ↦
      T.vSt u (T.node 0 u)) xd ρf s
    (8 * D ^ 2 / g.r₀) hs (fun u hu ↦ (hψ u hu).1) (fun u hu ↦ (hψ u hu).2) hnd hxc hrot
      hρc hci hsmall h00
  have hxiN : ∀ v, T.pl.xiN 0 v = Layer.frameE2 (T.pl.ψ v) := fun v ↦ by simp [Tower.TowerData.xiN]
  have hoff : ∀ u ∈ Icc 0 s, T.basePhaseOff u = ∫ v in (0 : ℝ)..u,
      inner ℝ (Layer.frameE2 (T.pl.ψ v)) (xd v) := by
    intro u hu
    unfold Tower.TowerData.basePhaseOff
    exact intervalIntegral.integral_congr_ae (row11_Lnode0_ring_aux_ae _ _ s u hu (fun v hv ↦ by
      rw [hxiN, hagree v hv]))
  have hX : ∀ u ∈ Icc 0 s,
      |inner ℝ (T.pl.xiN 0 u) (T.node 0 u - T.xc u) + T.basePhaseOff u| ≤ 8 * D ^ 2 / g.r₀ * s := by
    intro u hu
    rw [hxiN, hoff u hu]
    exact (hphase u hu).trans (mul_le_mul_of_nonneg_left hu.2 hB8)
  have hσ : Real.sqrt (κc * T.pl.base.A0) = Real.sqrt 1e5 := by rw [hB.normalisation]
  have hN0pos : 0 < T.pl.base.N0 := by
    have h := hB.N0_ge
    rw [hσ] at h
    have : 0 < Real.sqrt 1e5 := Real.sqrt_pos.mpr (by norm_num)
    linarith
  have hFd : Differentiable ℝ (fun y : R2 ↦ Pr.f (b.ell0⁻¹ • y)) := fun y ↦ by
    have h := ((Pr.hf.smooth.smooth.differentiable (by simp)) (b.ell0⁻¹ • y)).hasFDerivAt.comp y
      ((hasFDerivAt_id y).const_smul b.ell0⁻¹)
    exact h.differentiableAt
  refine ⟨hdD1, fun u hu ↦ ?_⟩
  have hl := hB.layer0 u hu.1
  simp only at hl
  obtain ⟨-, huL, -⟩ := hl
  have hv : T.vNode 0 u = vOfPsi g (fun z ↦ T.pl.Om0 u / T.pl.base.N0 ^ 2 * g.r₀ *
      Real.cos (T.pl.base.N0 * (inner ℝ (T.pl.xiN 0 u) (z - T.xc u) + T.basePhaseOff u)) *
      Pr.f (b.ell0⁻¹ • z)) (T.node 0 u) := by
    unfold Tower.TowerData.vNode Tower.TowerData.nodeRel
    exact huL (T.node 0 u)
  have hnn : ‖T.node 0 u‖ < ρ * b.ell0 := by
    have : ‖T.node 0 u‖ ≤ ‖T.node 0 u - T.xc u‖ + ‖T.xc u‖ := by
      calc ‖T.node 0 u‖ = ‖(T.node 0 u - T.xc u) + T.xc u‖ := by rw [sub_add_cancel]
        _ ≤ _ := norm_add_le _ _
    linarith [hdD u hu, hxcD u hu]
  obtain ⟨hF1, -, hFg⟩ := row11_Lnode0_ring_s_cyl_0_aux_flat Pr.f b.ell0 ρ b.ell0_pos hf1
      (T.node 0 u) hnn
  have hb := (row11_Lnode0_ring_aux_vOfPsi g (T.pl.Om0 u / T.pl.base.N0 ^ 2 * g.r₀) T.pl.base.N0
    (T.basePhaseOff u) (T.pl.xiN 0 u) (T.xc u)
      (fun y : R2 ↦ Pr.f (b.ell0⁻¹ • y)) hFd (T.node 0 u)).2
  rw [← hv] at hb
  have hrad : g.r₀ / 2 ≤ g.rad (T.node 0 u) := by
    have h2 := hcoord (T.node 0 u) 1
    change g.r₀ / 2 ≤ g.r₀ + T.node 0 u 1
    linarith [(abs_le.mp h2).1, hnn.le, hdD u hu, hxcD u hu, h3D,
      show ‖T.node 0 u‖ ≤ 3 * D from by
        calc ‖T.node 0 u‖ = ‖(T.node 0 u - T.xc u) + T.xc u‖ := by rw [sub_add_cancel]
          _ ≤ ‖T.node 0 u - T.xc u‖ + ‖T.xc u‖ := norm_add_le _ _
          _ ≤ 2 * D + D := add_le_add (hdD u hu) (hxcD u hu)
          _ = 3 * D := by ring]
  have hradinv : |g.rad (T.node 0 u)|⁻¹ ≤ 2 / g.r₀ := by
    rw [abs_of_pos (by linarith), inv_eq_one_div, div_le_div_iff₀ (by linarith) hr0]
    linarith
  have hsin : |Real.sin (T.pl.base.N0 *
      (inner ℝ (T.pl.xiN 0 u) (T.node 0 u - T.xc u) + T.basePhaseOff u))| ≤
      T.pl.base.N0 * (8 * D ^ 2 / g.r₀ * s) := by
    refine Real.abs_sin_le_abs.trans ?_
    rw [abs_mul, abs_of_pos hN0pos]
    exact mul_le_mul_of_nonneg_left (hX u hu) hN0pos.le
  have hξ : ‖T.pl.xiN 0 u‖ = 1 := by
    rw [hxiN]; exact BoussinesqBlowup.TowerEstimates.TowerData.siteJets_base_aux_norm_frameE2 _
  have hF1' : Pr.f (b.ell0⁻¹ • T.node 0 u) = 1 := hF1
  rw [hF1', hFg, hξ, norm_zero, mul_zero, add_zero, abs_one, mul_one, mul_one] at hb
  have hA : |T.pl.Om0 u / T.pl.base.N0 ^ 2 * g.r₀| = |T.pl.Om0 u| / T.pl.base.N0 ^ 2 * g.r₀ := by
    rw [abs_mul, abs_div, abs_of_pos (pow_pos hN0pos 2), abs_of_pos hr0]
  refine hb.trans ?_
  rw [hA, abs_of_pos hN0pos]
  calc |g.rad (T.node 0 u)|⁻¹ * (|T.pl.Om0 u| / T.pl.base.N0 ^ 2 * g.r₀ * T.pl.base.N0 *
        |Real.sin (T.pl.base.N0 *
            (inner ℝ (T.pl.xiN 0 u) (T.node 0 u - T.xc u) + T.basePhaseOff u))|)
      ≤ (2 / g.r₀) * (|T.pl.Om0 u| / T.pl.base.N0 ^ 2 * g.r₀ * T.pl.base.N0 *
        (T.pl.base.N0 * (8 * D ^ 2 / g.r₀ * s))) := by
        refine mul_le_mul hradinv (mul_le_mul_of_nonneg_left hsin (by positivity)) (by positivity)
            (by positivity)
    _ = 16 * |T.pl.Om0 u| * D ^ 2 * s / g.r₀ := by field_simp; ring

/-- Speed row of the base node: above a threshold, with the centre speed bound and node 1 close to
the centre, the base node satisfies `Lnode0`. -/
theorem row11_Lnode0_speed_ring (g : RingGeom) (κc : ℝ) (Pr : Layer.Profiles) (b : RingBaseParams g)
    (η : ℝ → ℝ) (hη : ReducedSystem.SteerCutoff η)
    (ρ : ℝ) (hρ : 0 < ρ) (hf1 : ∀ y : R2, ‖y‖ ≤ ρ → Pr.f y = 1)
    (Cr Cgh : ℝ → ℝ) (hCgh : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → 4 * Cr β + 3 * |Cr β| + 8 ≤ Cgh β) :
    ∃ thr : ℝ, ∀ (T : Tower.TowerData g κc Pr) (Cg : ℝ → ℝ) (k : ℕ) (s : ℝ), 0 ≤ s →
    thr ≤ T.pl.N 1 →
    s ≤ 2 * Real.log (T.pl.N 1) →
    (∀ β, Cr β ≤ Cg β) → T.gaugeL Cg 1 ≤ T.pl.N 1 ^ ((T.pl.P 1).β / 4) → T.BaseOKRing Cg b →
    T.SteerAlongRun η s → T.NodeKinematics k s →
    (∀ u ∈ Icc 0 s, HasDerivWithinAt T.pl.ψ (deriv T.pl.ψ u) (Icc 0 s) u ∧ |deriv T.pl.ψ u| ≤ 1) →
    (∀ u ∈ Icc 0 s, |T.pl.Om0 u| ≤ 3.3 * Real.sqrt (κc * T.pl.base.A0)) →
    IntervalIntegrable (fun u ↦ ‖T.xcDot u‖) MeasureTheory.volume 0 s →
    T.pl.base.N0 ^ 2 ≤ T.pl.N 1 →
    (∀ j, 1 ≤ j → j ≤ k → T.pl.N j ^ 2 ≤ T.pl.N (j + 1)) →
    (∀ u ∈ Icc 0 s, ‖T.xcDot u‖ ≤ 16 * T.pl.N 1 ^ (-2 + 2 * T.betaL 1) * T.gaugeL Cr 1 ^ 2) →
    ((∀ u ∈ Icc (T.pl.tIn 1) s, ‖T.nodeRel 1 u‖ ≤
      T.pl.N 1 ^ (-2 + 2 * T.betaL 1) * T.gaugeL Cgh 1) →
      T.Lnode0 Cgh 0 s) := by
  obtain ⟨δ₀, hδ₀⟩ : ∃ δ : ℝ, δ = min (g.r₀ / 6) (min (g.R₀ / 4) (ρ * b.ell0 / 4)) := ⟨_, rfl⟩
  have hδ₀p : 0 < δ₀ := by
    rw [hδ₀]; have := g.r₀_pos; have := g.R₀_pos; have := b.ell0_pos; positivity
  have hδr : δ₀ ≤ g.r₀ / 6 := by rw [hδ₀]; exact min_le_left _ _
  have hδR : δ₀ ≤ g.R₀ / 4 := by rw [hδ₀]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hδρ : δ₀ ≤ ρ * b.ell0 / 4 := by rw [hδ₀]; exact (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨N0, hN0⟩ := row11_Lnode0_ring_s_cyl_0_aux_thr (2 * Cr (1 / 80) + 1) (δ₀ / 32)
      (32768 / g.r₀ + 128) (by positivity)
  refine ⟨N0, ?_⟩
  intro T Cg k s hs hthr hsL _ _ hB hsteer hkin hψ _ hint _ _ hspeed hrel1
  have hr0 := g.r₀_pos
  have hβ1 : T.betaL 1 = 1 / 80 := by unfold Tower.TowerData.betaL; exact hB.beta1
  have hNpos : 0 < T.pl.N 1 := by
    have h : T.pl.N 1 = (T.pl.P 1).N := by simp [Tower.TowerData.N]
    rw [h]; exact Real.exp_pos _
  obtain ⟨hL16, hL1, hDle⟩ := hN0 (T.pl.N 1) hthr
  have hG : T.gaugeL Cr 1 = Real.log (T.pl.N 1) ^ Cr (1 / 80) := by
    unfold Tower.TowerData.gaugeL Layer.LayerParams.gauge
    rw [hB.beta1]; congr 1
  have hGh : T.gaugeL Cgh 1 = Real.log (T.pl.N 1) ^ Cgh (1 / 80) := by
    unfold Tower.TowerData.gaugeL Layer.LayerParams.gauge
    rw [hB.beta1]; congr 1
  have hLpos0 : 0 < Real.log (T.pl.N 1) := by linarith
  have hNpow0 : 0 ≤ T.pl.N 1 ^ (-2 + 2 * T.betaL 1) := Real.rpow_nonneg hNpos.le _
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = T.pl.N 1 ^ (-2 + 2 * T.betaL 1) * (16 * s * T.gaugeL Cr 1 ^ 2) :=
    ⟨_, rfl⟩
  have hDpos : 0 ≤ D := by rw [hD]; positivity
  have hG2r : T.gaugeL Cr 1 ^ 2 = Real.log (T.pl.N 1) ^ (2 * Cr (1 / 80)) := by
    rw [hG, ← Real.rpow_natCast (Real.log (T.pl.N 1) ^ Cr (1 / 80)) 2, ← Real.rpow_mul hLpos0.le]
    congr 1; push_cast; ring
  have hDδ : D ≤ δ₀ := by
    have h1 : 16 * s * T.gaugeL Cr 1 ^ 2 ≤ 32 * Real.log (T.pl.N 1) ^ (2 * Cr (1 / 80) + 1) := by
      rw [Real.rpow_add hLpos0, Real.rpow_one, hG2r]
      have := Real.rpow_nonneg hLpos0.le (2 * Cr (1 / 80))
      nlinarith
    have h2 : D ≤ 32 * (T.pl.N 1 ^ (-2 + 2 * (1 / 80 : ℝ)) * Real.log (T.pl.N 1) ^
        (2 * Cr (1 / 80) + 1)) := by
      rw [hD, hβ1]
      have := Real.rpow_nonneg hNpos.le (-2 + 2 * (1 / 80 : ℝ))
      nlinarith
    linarith
  have hdtot : ∀ u ∈ Icc 0 s, T.dTot 0 u ≤ D := by
    intro u hu
    unfold Tower.TowerData.dTot
    have hiu : IntervalIntegrable (fun v ↦ ‖T.xcDot v‖) MeasureTheory.volume 0 u :=
      hint.mono_set
        (by rw [Set.uIcc_of_le hu.1, Set.uIcc_of_le hs]; exact Set.Icc_subset_Icc le_rfl hu.2)
    calc ∫ v in (0 : ℝ)..u, ‖T.xcDot v‖
        ≤ ∫ v in (0 : ℝ)..u, 16 * T.pl.N 1 ^ (-2 + 2 * T.betaL 1) * T.gaugeL Cr 1 ^ 2 :=
          intervalIntegral.integral_mono_on hu.1 hiu intervalIntegrable_const
            (fun v hv ↦ hspeed v ⟨hv.1, hv.2.trans hu.2⟩)
      _ = u * (16 * T.pl.N 1 ^ (-2 + 2 * T.betaL 1) * T.gaugeL Cr 1 ^ 2) := by
          rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
      _ ≤ D := by
          rw [hD]
          have : 0 ≤ T.pl.N 1 ^ (-2 + 2 * T.betaL 1) * T.gaugeL Cr 1 ^ 2 := by positivity
          nlinarith [hu.2]
  obtain ⟨hdD1, hvel0⟩ := row11_vNode0_le_of_dTot_le g κc Pr b η hη ρ hf1 T Cg k s hs hB
      hsteer hkin hψ hint
    D hdtot (by linarith [hDδ, hδr]) (by linarith [hDδ, hδR])
      (by linarith [hDδ, hδρ, mul_pos hρ b.ell0_pos])
  have hvel : ∀ u ∈ Icc 0 s, ‖T.vNode 0 u‖ ≤
      |T.pl.Om0 u| * (T.pl.N 1 ^ (-4 + 4 * T.betaL 1) * T.gaugeL Cgh 1 ^ 3) := by
    intro u hu
    refine (hvel0 u hu).trans ?_
    have hL := hL1
    have hLpos : 0 < Real.log (T.pl.N 1) := by linarith
    have hD2 : D ^ 2 = T.pl.N 1 ^ (-4 + 4 * T.betaL 1) * (16 * s * T.gaugeL Cr 1 ^ 2) ^ 2 := by
      rw [hD, mul_pow, ← Real.rpow_natCast (T.pl.N 1 ^ (-2 + 2 * T.betaL 1)) 2,
          ← Real.rpow_mul hNpos.le]
      congr 2; push_cast; ring
    have hG4 : (T.gaugeL Cr 1 ^ 2) ^ 2 = Real.log (T.pl.N 1) ^ (4 * Cr (1 / 80)) := by
      rw [hG2r, ← Real.rpow_natCast (Real.log (T.pl.N 1) ^ (2 * Cr (1 / 80))) 2,
          ← Real.rpow_mul hLpos.le]
      congr 1; push_cast; ring
    have hGh3 : T.gaugeL Cgh 1 ^ 3 = Real.log (T.pl.N 1) ^ (3 * Cgh (1 / 80)) := by
      rw [hGh, ← Real.rpow_natCast (Real.log (T.pl.N 1) ^ Cgh (1 / 80)) 3, ← Real.rpow_mul hLpos.le]
      congr 1; push_cast; ring
    have hkey : 16 * (16 * s * T.gaugeL Cr 1 ^ 2) ^ 2 * s / g.r₀ ≤ T.gaugeL Cgh 1 ^ 3 := by
      rw [hGh3]
      have e0 : 16 * (16 * s * T.gaugeL Cr 1 ^ 2) ^ 2 * s / g.r₀ =
          (4096 / g.r₀) * (s ^ 3 * Real.log (T.pl.N 1) ^ (4 * Cr (1 / 80))) := by grind
      rw [e0]
      have h64 : 32768 / g.r₀ ≤ Real.log (T.pl.N 1) := by linarith
      have hp0 : 0 ≤ Real.log (T.pl.N 1) ^ (4 * Cr (1 / 80)) := Real.rpow_nonneg hLpos.le _
      have hs3 : s ^ 3 ≤ (2 * Real.log (T.pl.N 1)) ^ 3 := pow_le_pow_left₀ hs hsL 3
      calc 4096 / g.r₀ * (s ^ 3 * Real.log (T.pl.N 1) ^ (4 * Cr (1 / 80)))
          ≤ 4096 / g.r₀ * ((2 * Real.log (T.pl.N 1)) ^ 3 *
            Real.log (T.pl.N 1) ^ (4 * Cr (1 / 80))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs3 hp0) (by positivity)
        _ = 32768 / g.r₀ * (Real.log (T.pl.N 1) ^ 3 * Real.log (T.pl.N 1) ^ (4 * Cr (1 / 80))) := by
          ring
        _ ≤ Real.log (T.pl.N 1) *
            (Real.log (T.pl.N 1) ^ 3 * Real.log (T.pl.N 1) ^ (4 * Cr (1 / 80))) :=
            mul_le_mul_of_nonneg_right h64 (by positivity)
        _ = Real.log (T.pl.N 1) ^ (4 * Cr (1 / 80)) * Real.log (T.pl.N 1) ^ 4 := by ring
        _ = Real.log (T.pl.N 1) ^ (4 * Cr (1 / 80)) * Real.log (T.pl.N 1) ^ ((4 : ℕ) : ℝ) := by
            norm_num
        _ = Real.log (T.pl.N 1) ^ (4 * Cr (1 / 80) + ((4 : ℕ) : ℝ)) := by rw [← Real.rpow_add hLpos]
        _ ≤ Real.log (T.pl.N 1) ^ (3 * Cgh (1 / 80)) := Real.rpow_le_rpow_of_exponent_le hL (by
            have hfl := hCgh (1 / 80) (by norm_num) (by norm_num)
            push_cast; linarith [abs_nonneg (Cr (1 / 80)), neg_abs_le (Cr (1 / 80))])
    have hfin : 16 * |T.pl.Om0 u| * D ^ 2 * s / g.r₀ =
        |T.pl.Om0 u| * (T.pl.N 1 ^ (-4 + 4 * T.betaL 1) *
            (16 * (16 * s * T.gaugeL Cr 1 ^ 2) ^ 2 * s / g.r₀)) := by
      grind
    rw [hfin]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hkey (Real.rpow_nonneg hNpos.le _))
        (abs_nonneg _)
  have hk2 : 64 * s * T.gaugeL Cr 1 ^ 2 ≤ T.gaugeL Cgh 1 := by
    have hL := hL1
    have hLpos : 0 < Real.log (T.pl.N 1) := by linarith
    have ha2 : 2 * Cr (1 / 80) + 2 ≤ Cgh (1 / 80) := by grind
    rw [hG2r, hGh]
    have h8 : 128 ≤ Real.log (T.pl.N 1) := by
      have : 0 < 32768 / g.r₀ := by positivity
      linarith
    have hp0 : 0 ≤ Real.log (T.pl.N 1) ^ (2 * Cr (1 / 80)) := Real.rpow_nonneg hLpos.le _
    have h64s : 64 * s ≤ Real.log (T.pl.N 1) * Real.log (T.pl.N 1) := by nlinarith
    calc 64 * s * Real.log (T.pl.N 1) ^ (2 * Cr (1 / 80))
        ≤ Real.log (T.pl.N 1) * Real.log (T.pl.N 1) * Real.log (T.pl.N 1) ^ (2 * Cr (1 / 80)) :=
          mul_le_mul_of_nonneg_right h64s hp0
      _ = Real.log (T.pl.N 1) ^ (2 * Cr (1 / 80)) * Real.log (T.pl.N 1) ^ 2 := by ring
      _ = Real.log (T.pl.N 1) ^ (2 * Cr (1 / 80)) * Real.log (T.pl.N 1) ^ ((2 : ℕ) : ℝ) := by
        rw [Real.rpow_natCast]
      _ = Real.log (T.pl.N 1) ^ (2 * Cr (1 / 80) + ((2 : ℕ) : ℝ)) := by rw [← Real.rpow_add hLpos]
      _ ≤ Real.log (T.pl.N 1) ^ Cgh (1 / 80) :=
        Real.rpow_le_rpow_of_exponent_le hL (by push_cast; linarith)
  have h4D : 32 * s * T.gaugeL Cr 1 ^ 2 ≤ T.gaugeL Cgh 1 / 2 := by linarith
  have h2D : 2 * D ≤ T.pl.N 1 ^ (-2 + 2 * T.betaL 1) * T.gaugeL Cgh 1 / 2 := by
    rw [hD]
    calc 2 * (T.pl.N 1 ^ (-2 + 2 * T.betaL 1) * (16 * s * T.gaugeL Cr 1 ^ 2))
        = T.pl.N 1 ^ (-2 + 2 * T.betaL 1) * (32 * s * T.gaugeL Cr 1 ^ 2) := by ring
      _ ≤ T.pl.N 1 ^ (-2 + 2 * T.betaL 1) * (T.gaugeL Cgh 1 / 2) :=
        mul_le_mul_of_nonneg_left h4D hNpow0
      _ = T.pl.N 1 ^ (-2 + 2 * T.betaL 1) * T.gaugeL Cgh 1 / 2 := by ring
  have htIn1 : T.pl.tIn 1 = 0 := by
    change T.pl.t (1 - 1) = 0
    simpa using hB.t_zero
  have hGh0' : 0 ≤ T.pl.N 1 ^ (-2 + 2 * T.betaL 1) * T.gaugeL Cgh 1 :=
    mul_nonneg hNpow0 (by rw [hGh]; exact Real.rpow_nonneg (by linarith) _)
  have hsep : ∀ u ∈ Icc 0 s, T.pl.tIn 1 ≤ u →
      ‖T.sepVec 0 u‖ ≤ 2 * T.pl.N 1 ^ (-2 + 2 * T.betaL 1) * T.gaugeL Cgh 1 := by
    intro u hu _
    rw [mul_assoc]
    have h1 := hrel1 u ⟨by rw [htIn1]; exact hu.1, hu.2⟩
    have he : T.sepVec 0 u = T.nodeRel 1 u - (T.node 0 u - T.xc u) := by
      unfold Tower.TowerData.sepVec Tower.TowerData.nodeRel; abel
    rw [he]
    refine (norm_sub_le _ _).trans ?_
    linarith [hdD1 u hu, h2D, hGh0']
  have hdist0 : ∀ u ∈ Icc 0 s, ‖T.nodeRel 0 u‖ ≤
      2 * T.pl.N 1 ^ (-2 + 2 * T.betaL 1) * T.gaugeL Cgh 1 := by
    intro u hu
    have hGh0 : 0 ≤ T.gaugeL Cgh 1 := by rw [hGh]; exact Real.rpow_nonneg (by linarith) _
    unfold Tower.TowerData.nodeRel
    have := hdD1 u hu
    have : 0 ≤ T.pl.N 1 ^ (-2 + 2 * T.betaL 1) * T.gaugeL Cgh 1 := mul_nonneg hNpow0 hGh0
    linarith [h2D]
  exact ⟨hvel, hsep, hdist0⟩

/-- For large `N`, `log N ≥ L₀`, `log N ≥ 1` and `N^(-2+2/80) N^(1/320) ≤ δ`. -/
private theorem row11_Lnode0_exc_ring_s_tr_5_aux_thr2 (δ L0 : ℝ) (hδ : 0 < δ) :
    ∃ N0 : ℝ, ∀ N : ℝ, N0 ≤ N → L0 ≤ Real.log N ∧ 1 ≤ Real.log N ∧
      N ^ (-2 + 2 * (1/80 : ℝ)) * N ^ ((1/80 : ℝ) / 4) ≤ δ := by
  have h1 : ∀ᶠ N : ℝ in atTop, L0 ≤ Real.log N := Real.tendsto_log_atTop.eventually_ge_atTop L0
  have h2 : ∀ᶠ N : ℝ in atTop, 1 ≤ Real.log N := Real.tendsto_log_atTop.eventually_ge_atTop 1
  have hlim : Tendsto (fun N : ℝ ↦ N ^ (-(631 / 320 : ℝ))) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by norm_num)
  have h3 : ∀ᶠ N : ℝ in atTop, N ^ (-(631 / 320 : ℝ)) ≤ δ := hlim.eventually_le_const hδ
  have h4 : ∀ᶠ N : ℝ in atTop, 0 < N := eventually_gt_atTop 0
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp (((h1.and h2).and h3).and h4)
  refine ⟨N0, fun N hN ↦ ?_⟩
  obtain ⟨⟨⟨hL, h1'⟩, h3'⟩, hpos⟩ := hN0 N hN
  refine ⟨hL, h1', ?_⟩
  have e : N ^ (-2 + 2 * (1/80 : ℝ)) * N ^ ((1/80 : ℝ) / 4) = N ^ (-(631 / 320 : ℝ)) := by
    rw [← Real.rpow_add hpos]
    congr 1
    norm_num
  rw [e]
  exact h3'

/-- Main step of the base excursion row: the base node has velocity at most `|Ω₀| N₁^(-4+4β₁) P³`,
separation from node 1 and offset from the centre at most `2 N₁^(-2+2β₁) P`. -/
private theorem row11_Lnode0_exc_ring_s_ba_1_aux_main (g : RingGeom) (κc : ℝ) (Pr : Layer.Profiles)
    (b : RingBaseParams g) (η : ℝ → ℝ)
    (hη : ReducedSystem.SteerCutoff η) (ρ : ℝ) (hρ : 0 < ρ)
    (hf1 : ∀ y : R2, ‖y‖ ≤ ρ → Pr.f y = 1) (X : ℝ → ℝ) :
    ∃ thr : ℝ, ∀ (T : Tower.TowerData g κc Pr) (Cg En : ℝ → ℝ) (k : ℕ) (s : ℝ), 0 ≤ s →
    thr ≤ T.pl.N 1 → s ≤ 2 * Real.log (T.pl.N 1) →
    (∀ β, X β ≤ Cg β) → T.gaugeL Cg 1 ≤ T.pl.N 1 ^ ((T.pl.P 1).β / 4) → T.BaseOKRing Cg b →
    T.SteerAlongRun η s → T.NodeKinematics k s →
    (∀ u ∈ Icc 0 s, HasDerivWithinAt T.pl.ψ (deriv T.pl.ψ u) (Icc 0 s) u ∧ |deriv T.pl.ψ u| ≤ 1) →
    (∀ u ∈ Icc 0 s, |T.pl.Om0 u| ≤ 3.3 * Real.sqrt (κc * T.pl.base.A0)) →
    IntervalIntegrable (fun u ↦ ‖T.xcDot u‖) MeasureTheory.volume 0 s →
    T.pl.base.N0 ^ 2 ≤ T.pl.N 1 →
    (∀ u ∈ Icc 0 s, T.dTot 0 u ≤ T.pl.N 1 ^ (-2 + 2 * T.betaL 1) * T.gaugeL X 1) →
    T.gaugeL En 1 ≤ T.gaugeL X 1 → Real.log (T.pl.N 1) ^ 2 ≤ T.gaugeL X 1 →
    (∀ u ∈ Icc (T.pl.tIn 1) s, ‖T.nodeRel 1 u‖ ≤ T.pl.N 1 ^ (-2 + 2 * T.betaL 1) * T.gaugeL En 1) →
      (∀ u ∈ Icc 0 s, ‖T.vNode 0 u‖ ≤
        |T.pl.Om0 u| * (T.pl.N 1 ^ (-4 + 4 * T.betaL 1) * T.gaugeL X 1 ^ 3)) ∧
      (∀ u ∈ Icc 0 s, T.pl.tIn 1 ≤ u →
        ‖T.sepVec 0 u‖ ≤ 2 * T.pl.N 1 ^ (-2 + 2 * T.betaL 1) * T.gaugeL X 1) ∧
      (∀ u ∈ Icc 0 s, ‖T.nodeRel 0 u‖ ≤ 2 * T.pl.N 1 ^ (-2 + 2 * T.betaL 1) * T.gaugeL X 1) := by
  obtain ⟨δ₀, hδ₀⟩ : ∃ δ : ℝ, δ = min (g.r₀ / 6) (min (g.R₀ / 4) (ρ * b.ell0 / 4)) := ⟨_, rfl⟩
  have hδ₀p : 0 < δ₀ := by
    rw [hδ₀]; have := g.r₀_pos; have := g.R₀_pos; have := b.ell0_pos; positivity
  have hδr : δ₀ ≤ g.r₀ / 6 := by rw [hδ₀]; exact min_le_left _ _
  have hδR : δ₀ ≤ g.R₀ / 4 := by rw [hδ₀]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hδρ : δ₀ ≤ ρ * b.ell0 / 4 := by rw [hδ₀]; exact (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨N0, hN0⟩ := row11_Lnode0_exc_ring_s_tr_5_aux_thr2 δ₀ (32 / g.r₀ + 2) hδ₀p
  refine ⟨N0, ?_⟩
  intro T Cg En k s hs hthr hsL hXCg hSL hB hsteer hkin hψ _ hint _ hdtotX hEX hL2X hrel1
  have hr0 := g.r₀_pos
  have hβ1 : T.betaL 1 = 1 / 80 := by unfold Tower.TowerData.betaL; exact hB.beta1
  have hNpos : 0 < T.pl.N 1 := by
    have h : T.pl.N 1 = (T.pl.P 1).N := by simp [Tower.TowerData.N]
    rw [h]; exact Real.exp_pos _
  obtain ⟨hL0, hL1, hDle⟩ := hN0 (T.pl.N 1) hthr
  have hL32 : 32 / g.r₀ ≤ Real.log (T.pl.N 1) := by linarith
  have hLpos0 : 0 < Real.log (T.pl.N 1) := by linarith
  have hGX : T.gaugeL X 1 = Real.log (T.pl.N 1) ^ X (1 / 80) := by
    unfold Tower.TowerData.gaugeL Layer.LayerParams.gauge
    rw [hB.beta1]; congr 1
  have hGg : T.gaugeL Cg 1 = Real.log (T.pl.N 1) ^ Cg (1 / 80) := by
    unfold Tower.TowerData.gaugeL Layer.LayerParams.gauge
    rw [hB.beta1]; congr 1
  have hGX0 : 0 ≤ T.gaugeL X 1 := by rw [hGX]; exact Real.rpow_nonneg hLpos0.le _
  have hNpow0 : 0 ≤ T.pl.N 1 ^ (-2 + 2 * T.betaL 1) := Real.rpow_nonneg hNpos.le _
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = T.pl.N 1 ^ (-2 + 2 * T.betaL 1) * T.gaugeL X 1 := ⟨_, rfl⟩
  have hDpos : 0 ≤ D := by rw [hD]; exact mul_nonneg hNpow0 hGX0
  have hXg : T.gaugeL X 1 ≤ T.gaugeL Cg 1 := by
    rw [hGX, hGg]; exact Real.rpow_le_rpow_of_exponent_le hL1 (hXCg (1 / 80))
  have hDδ : D ≤ δ₀ := by
    have h1 : D ≤ T.pl.N 1 ^ (-2 + 2 * T.betaL 1) * T.pl.N 1 ^ ((T.pl.P 1).β / 4) := by
      rw [hD]; exact mul_le_mul_of_nonneg_left (hXg.trans hSL) hNpow0
    rw [hβ1, hB.beta1] at h1
    exact h1.trans hDle
  have hdtot : ∀ u ∈ Icc 0 s, T.dTot 0 u ≤ D := fun u hu ↦ by rw [hD]; exact hdtotX u hu
  obtain ⟨hdD1, hvel0⟩ := row11_vNode0_le_of_dTot_le g κc Pr b η hη ρ hf1 T Cg k s hs hB
      hsteer hkin hψ hint
    D hdtot (by linarith [hDδ, hδr]) (by linarith [hDδ, hδR])
      (by linarith [hDδ, hδρ, mul_pos hρ b.ell0_pos])
  have hvel : ∀ u ∈ Icc 0 s, ‖T.vNode 0 u‖ ≤
      |T.pl.Om0 u| * (T.pl.N 1 ^ (-4 + 4 * T.betaL 1) * T.gaugeL X 1 ^ 3) := by
    intro u hu
    refine (hvel0 u hu).trans ?_
    have hD2 : D ^ 2 = T.pl.N 1 ^ (-4 + 4 * T.betaL 1) * T.gaugeL X 1 ^ 2 := by
      rw [hD, mul_pow, ← Real.rpow_natCast (T.pl.N 1 ^ (-2 + 2 * T.betaL 1)) 2,
          ← Real.rpow_mul hNpos.le]
      congr 2; push_cast; ring
    have hkey : 16 * s / g.r₀ ≤ T.gaugeL X 1 := by
      have h1 : 16 * s / g.r₀ ≤ 32 * Real.log (T.pl.N 1) / g.r₀ := by
        rw [div_le_div_iff_of_pos_right hr0]; linarith
      have h2 : 32 * Real.log (T.pl.N 1) / g.r₀ ≤ Real.log (T.pl.N 1) ^ 2 := by
        rw [div_le_iff₀ hr0]
        have h32 : 32 ≤ Real.log (T.pl.N 1) * g.r₀ := by
          have := hL32; rwa [div_le_iff₀ hr0] at this
        calc 32 * Real.log (T.pl.N 1) = Real.log (T.pl.N 1) * 32 := by ring
          _ ≤ Real.log (T.pl.N 1) * (Real.log (T.pl.N 1) * g.r₀) :=
            mul_le_mul_of_nonneg_left h32 hLpos0.le
          _ = Real.log (T.pl.N 1) ^ 2 * g.r₀ := by ring
      exact h1.trans (h2.trans hL2X)
    have hfin : 16 * |T.pl.Om0 u| * D ^ 2 * s / g.r₀ =
        |T.pl.Om0 u| * (T.pl.N 1 ^ (-4 + 4 * T.betaL 1) * T.gaugeL X 1 ^ 2 * (16 * s / g.r₀)) := by
      grind
    rw [hfin]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have hN4 : 0 ≤ T.pl.N 1 ^ (-4 + 4 * T.betaL 1) := Real.rpow_nonneg hNpos.le _
    calc T.pl.N 1 ^ (-4 + 4 * T.betaL 1) * T.gaugeL X 1 ^ 2 * (16 * s / g.r₀)
        ≤ T.pl.N 1 ^ (-4 + 4 * T.betaL 1) * T.gaugeL X 1 ^ 2 * T.gaugeL X 1 :=
          mul_le_mul_of_nonneg_left hkey (mul_nonneg hN4 (sq_nonneg _))
      _ = T.pl.N 1 ^ (-4 + 4 * T.betaL 1) * T.gaugeL X 1 ^ 3 := by ring
  have htIn1 : T.pl.tIn 1 = 0 := by
    change T.pl.t (1 - 1) = 0
    simpa using hB.t_zero
  have hEnX : T.pl.N 1 ^ (-2 + 2 * T.betaL 1) * T.gaugeL En 1 ≤ D := by
    rw [hD]; exact mul_le_mul_of_nonneg_left hEX hNpow0
  have hsep : ∀ u ∈ Icc 0 s, T.pl.tIn 1 ≤ u →
      ‖T.sepVec 0 u‖ ≤ 2 * T.pl.N 1 ^ (-2 + 2 * T.betaL 1) * T.gaugeL X 1 := by
    intro u hu _
    rw [mul_assoc, ← hD]
    have h1 := hrel1 u ⟨by rw [htIn1]; exact hu.1, hu.2⟩
    have he : T.sepVec 0 u = T.nodeRel 1 u - (T.node 0 u - T.xc u) := by
      unfold Tower.TowerData.sepVec Tower.TowerData.nodeRel; abel
    rw [he]
    refine (norm_sub_le _ _).trans ?_
    linarith [hdD1 u hu, hEnX]
  have hdist0 : ∀ u ∈ Icc 0 s, ‖T.nodeRel 0 u‖ ≤
      2 * T.pl.N 1 ^ (-2 + 2 * T.betaL 1) * T.gaugeL X 1 := by
    intro u hu
    rw [mul_assoc, ← hD]
    unfold Tower.TowerData.nodeRel
    linarith [hdD1 u hu, hDpos]
  exact ⟨hvel, hsep, hdist0⟩

/-- Excursion row of the base node: above a threshold, with the distance bound of the centre and
node 1 close to the centre, the base node satisfies `Lnode0`. -/
theorem row11_Lnode0_exc_ring (g : RingGeom) (κc : ℝ) (Pr : Layer.Profiles) (b : RingBaseParams g)
    (η : ℝ → ℝ) (hη : ReducedSystem.SteerCutoff η)
    (ρ : ℝ) (hρ : 0 < ρ) (hf1 : ∀ y : R2, ‖y‖ ≤ ρ → Pr.f y = 1) (X : ℝ → ℝ) :
    ∃ thr : ℝ, ∀ (T : Tower.TowerData g κc Pr) (Cg En : ℝ → ℝ) (k : ℕ) (s : ℝ), 0 ≤ s →
    thr ≤ T.pl.N 1 → s ≤ 2 * Real.log (T.pl.N 1) →
    (∀ β, X β ≤ Cg β) → T.gaugeL Cg 1 ≤ T.pl.N 1 ^ ((T.pl.P 1).β / 4) → T.BaseOKRing Cg b →
    T.SteerAlongRun η s → T.NodeKinematics k s →
    (∀ u ∈ Icc 0 s, HasDerivWithinAt T.pl.ψ (deriv T.pl.ψ u) (Icc 0 s) u ∧ |deriv T.pl.ψ u| ≤ 1) →
    (∀ u ∈ Icc 0 s, |T.pl.Om0 u| ≤ 3.3 * Real.sqrt (κc * T.pl.base.A0)) →
    IntervalIntegrable (fun u ↦ ‖T.xcDot u‖) MeasureTheory.volume 0 s →
    T.pl.base.N0 ^ 2 ≤ T.pl.N 1 →
    (∀ u ∈ Icc 0 s, T.dTot 0 u ≤ T.pl.N 1 ^ (-2 + 2 * T.betaL 1) * T.gaugeL X 1) →
    T.gaugeL En 1 ≤ T.gaugeL X 1 → Real.log (T.pl.N 1) ^ 2 ≤ T.gaugeL X 1 →
    ((∀ u ∈ Icc (T.pl.tIn 1) s, ‖T.nodeRel 1 u‖ ≤ T.pl.N 1 ^ (-2 + 2 * T.betaL 1) * T.gaugeL En 1) →
      T.Lnode0 X 0 s) := by
  obtain ⟨thr, hmain⟩ := row11_Lnode0_exc_ring_s_ba_1_aux_main g κc Pr b η hη ρ hρ hf1 X
  refine ⟨thr,
      fun T Cg En k s hs hthr hsL hXCg hSL hB hsteer hkin hψ hOm hint hN01
      hdtotX hEX hL2X hrel1 ↦ ?_⟩
  obtain ⟨hv, hsp, hd⟩ := hmain T Cg En k s hs hthr hsL hXCg hSL hB hsteer hkin hψ hOm hint hN01
      hdtotX hEX hL2X hrel1
  exact ⟨hv, hsp, hd⟩

end Tower
end EulerBlowup.Ring
