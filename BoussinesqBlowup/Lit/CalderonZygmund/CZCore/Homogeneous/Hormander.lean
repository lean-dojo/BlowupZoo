/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Constructions.HaarToSphere

public import BoussinesqBlowup.Lit.CalderonZygmund.CZCore.Basic
public import CAS.CEGA
public import Mathlib.Tactic.Inclusion.Extension.Core.Core
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Order.CompletePartialOrder

/-!
# Homogeneous kernels and Hörmander's condition

The kernels `homKer Ω = Ω (z / |z|) |z|^(-n)` with an angular part `Ω` that is bounded, `C^1` and
of mean zero. They are bounded by `L |z|^(-n)` (`norm_homKer_le`), have derivatives bounded by
`C |z|^(-n-1)` (`norm_fderiv_homKer_le`), satisfy Hörmander's condition uniformly in the
truncation (`truncated_hormander_uniform`), and every truncation to a shell `a < |z| < b` has
integral zero (`integral_truncate_homKer_eq_zero`). The dyadic shells `shellKer Ω j`, the
truncations to `2^j < |z| < 2^(j+1)`, are the pieces that `truncated_L2_dyadic` sums with the
Cotlar-Stein lemma.
-/

public section

set_option maxSynthPendingDepth 3

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal Convolution

noncomputable section

namespace BoussinesqBlowup.Lit.CalderonZygmund

variable {n : ℕ}

/-- `homKer Ω z = Ω (z / |z|) |z|^(-n)` away from the origin. -/
private theorem homKer_smul_aux (Ω : En n → ℂ) {z : En n} (hz : z ≠ 0) :
    homKer Ω z = Ω (‖z‖⁻¹ • z) * (((‖z‖ ^ n)⁻¹ : ℝ) : ℂ) := by
  simp [homKer, hz]

/-- The homogeneous kernel has degree `-n`: `homKer Ω (t z) = t^(-n) homKer Ω z` for `t > 0`. -/
private theorem homKer_smul (Ω : En n → ℂ) {t : ℝ} (ht : 0 < t) (z : En n) :
    homKer Ω (t • z) = (((t ^ n)⁻¹ : ℝ) : ℂ) * homKer Ω z := by
  by_cases hz : z = 0
  · simp [hz, homKer]
  · have htz : t • z ≠ 0 := smul_ne_zero ht.ne' hz
    have hz' : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
    rw [homKer_smul_aux Ω htz, homKer_smul_aux Ω hz, norm_smul, Real.norm_of_nonneg ht.le,
      smul_smul]
    have h1 : (t * ‖z‖)⁻¹ * t = ‖z‖⁻¹ := by field_simp
    rw [h1, mul_pow, mul_inv, Complex.ofReal_mul]
    ring

/-- `z / |z|` is a unit vector for `z ≠ 0`. -/
private theorem norm_homKer_le_aux {z : En n} (hz : z ≠ 0) : ‖‖z‖⁻¹ • z‖ = 1 := by
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]

/-- `|homKer Ω z| ≤ L |z|^(-n)` for `z ≠ 0`. -/
theorem norm_homKer_le {L : ℝ} {Ω : En n → ℂ} (h : AngularPart L Ω) {z : En n} (hz : z ≠ 0) :
    ‖homKer Ω z‖ ≤ L * ‖z‖ ^ (-(n : ℝ)) := by
  rw [homKer_smul_aux Ω hz, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    Real.rpow_neg (norm_nonneg _), Real.rpow_natCast]
  gcongr
  exact h.bound _ (norm_homKer_le_aux hz)

/-- The homogeneous kernel is continuous away from the origin. -/
private theorem continuousOn_homKer {L : ℝ} {Ω : En n → ℂ} (h : AngularPart L Ω) :
    ContinuousOn (homKer Ω) {z : En n | z ≠ 0} := by
  have h1 : ContinuousOn (fun z : En n ↦ ‖z‖⁻¹ • z) {z : En n | z ≠ 0} :=
    (continuous_norm.continuousOn.inv₀ fun z hz ↦ norm_ne_zero_iff.mpr hz).smul continuousOn_id
  have h2 : MapsTo (fun z : En n ↦ ‖z‖⁻¹ • z) {z : En n | z ≠ 0}
      {z : En n | 1 / 2 < ‖z‖ ∧ ‖z‖ < 2} := by
    intro z hz
    simp only [mem_ofPred_eq, norm_homKer_le_aux hz]
    norm_num
  have h3 : ContinuousOn (fun z : En n ↦ Ω (‖z‖⁻¹ • z)) {z : En n | z ≠ 0} :=
    h.smooth.continuousOn.comp h1 h2
  have h4 : ContinuousOn (fun z : En n ↦ (((‖z‖ ^ n)⁻¹ : ℝ) : ℂ)) {z : En n | z ≠ 0} :=
    Complex.continuous_ofReal.comp_continuousOn
      ((continuous_norm.pow n).continuousOn.inv₀ fun z hz ↦ pow_ne_zero _ (norm_ne_zero_iff.mpr hz))
  exact (h3.mul h4).congr fun z hz ↦ homKer_smul_aux Ω hz

/-- The homogeneous kernel is a.e. strongly measurable. -/
theorem aestronglyMeasurable_homKer {L : ℝ} {Ω : En n → ℂ} (h : AngularPart L Ω) :
    AEStronglyMeasurable (homKer Ω) volume := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    exact (stronglyMeasurable_const' fun x y ↦
      congrArg (homKer Ω) (PiLp.ext fun i ↦ i.elim0)).aestronglyMeasurable
  · have : Nontrivial (En n) :=
      Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; exact hn)
    have hset : {z : En n | z ≠ 0} = ({0} : Set (En n))ᶜ := by rfl
    have h1 : AEStronglyMeasurable (homKer Ω) (volume.restrict {z : En n | z ≠ 0}) :=
      (continuousOn_homKer h).aestronglyMeasurable (measurableSet_singleton (0 : En n)).compl
    rwa [hset, restrict_compl_singleton] at h1

/-- `w ↦ w / |w|` is `C^1` away from the origin. -/
private theorem contDiffOn_homKer_aux1 {z : En n} (hz : z ≠ 0) :
    ContDiffAt ℝ 1 (fun w : En n ↦ ‖w‖⁻¹ • w) z :=
  ((contDiffAt_norm ℝ hz).inv (norm_ne_zero_iff.mpr hz)).smul contDiffAt_id

/-- `w ↦ |w|^(-n)` is `C^1` away from the origin. -/
private theorem contDiffOn_homKer_aux2 {z : En n} (hz : z ≠ 0) :
    ContDiffAt ℝ 1 (fun w : En n ↦ (‖w‖ ^ n)⁻¹) z :=
  ((contDiffAt_norm ℝ hz).pow n).inv (pow_ne_zero _ (norm_ne_zero_iff.mpr hz))

/-- The shell `1/2 < |w| < 2` is a neighbourhood of `z / |z|`. -/
private theorem contDiffOn_homKer_aux3 {z : En n} (hz : z ≠ 0) :
    {w : En n | 1 / 2 < ‖w‖ ∧ ‖w‖ < 2} ∈ 𝓝 (‖z‖⁻¹ • z) := by
  refine ((isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)).mem_nhds ⟨?_, ?_⟩
  · change 1 / 2 < ‖‖z‖⁻¹ • z‖
    rw [norm_homKer_le_aux hz]; norm_num
  · change ‖‖z‖⁻¹ • z‖ < 2
    rw [norm_homKer_le_aux hz]; norm_num

/-- The homogeneous kernel is `C^1` at every `z ≠ 0`. -/
private theorem contDiffOn_homKer_aux4 {L : ℝ} {Ω : En n → ℂ} (h : AngularPart L Ω)
    {z : En n} (hz : z ≠ 0) :
    ContDiffAt ℝ 1 (homKer Ω) z := by
  have hΩ : ContDiffAt ℝ 1 Ω (‖z‖⁻¹ • z) := h.smooth.contDiffAt (contDiffOn_homKer_aux3 hz)
  have hc : ContDiffAt ℝ 1 (fun w : En n ↦ Ω (‖w‖⁻¹ • w)) z :=
    ContDiffAt.comp z (f := fun w : En n ↦ ‖w‖⁻¹ • w) hΩ (contDiffOn_homKer_aux1 hz)
  have hd : ContDiffAt ℝ 1 (fun w : En n ↦ (((‖w‖ ^ n)⁻¹ : ℝ) : ℂ)) z :=
    ContDiffAt.comp z (f := fun w : En n ↦ (‖w‖ ^ n)⁻¹) Complex.ofRealCLM.contDiff.contDiffAt
      (contDiffOn_homKer_aux2 hz)
  refine (hc.mul hd).congr_of_eventuallyEq ?_
  filter_upwards [eventually_ne_nhds hz] with w hw
  rw [homKer_smul_aux Ω hw]

/-- The homogeneous kernel is `C^1` away from the origin. -/
private theorem contDiffOn_homKer {L : ℝ} {Ω : En n → ℂ} (h : AngularPart L Ω) :
    ContDiffOn ℝ 1 (homKer Ω) {z : En n | z ≠ 0} := by
  intro z hz
  exact (contDiffOn_homKer_aux4 h hz).contDiffWithinAt

/-- The derivative of `w ↦ w / |w|` is bounded on the unit sphere. -/
private theorem norm_fderiv_homKer_le_aux1 (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ u : En n, ‖u‖ = 1 →
    ‖fderiv ℝ (fun w : En n ↦ ‖w‖⁻¹ • w) u‖ ≤ C := by
  have hcont : ContinuousOn (fun u : En n ↦ fderiv ℝ (fun w : En n ↦ ‖w‖⁻¹ • w) u)
      (sphere (0:En n) 1) := by
    refine continuousOn_of_forall_continuousAt fun u hu ↦ ?_
    have hu0 : u ≠ 0 := by rintro rfl; simp at hu
    exact (contDiffOn_homKer_aux1 hu0).continuousAt_fderiv (by simp)
  obtain ⟨C, hC⟩ := (isCompact_sphere (0:En n) 1).exists_bound_of_continuousOn hcont
  exact ⟨max C 0, le_max_right _ _, fun u hu ↦ (hC u (by simpa using hu)).trans (le_max_left _ _)⟩

/-- The derivative of `w ↦ |w|^(-n)` is bounded on the unit sphere. -/
private theorem norm_fderiv_homKer_le_aux2 (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ u : En n, ‖u‖ = 1 →
    ‖fderiv ℝ (fun w : En n ↦ (‖w‖ ^ n)⁻¹) u‖ ≤ C := by
  have hcont : ContinuousOn (fun u : En n ↦ fderiv ℝ (fun w : En n ↦ (‖w‖ ^ n)⁻¹) u)
      (sphere (0:En n) 1) := by
    refine continuousOn_of_forall_continuousAt fun u hu ↦ ?_
    have hu0 : u ≠ 0 := by rintro rfl; simp at hu
    exact (contDiffOn_homKer_aux2 hu0).continuousAt_fderiv (by simp)
  obtain ⟨C, hC⟩ := (isCompact_sphere (0:En n) 1).exists_bound_of_continuousOn hcont
  exact ⟨max C 0, le_max_right _ _, fun u hu ↦ (hC u (by simpa using hu)).trans (le_max_left _ _)⟩

/-- On the unit sphere, the derivative of the kernel is at most `L` times the derivatives of the two
factors. -/
private theorem norm_fderiv_homKer_le_aux3 {L : ℝ} {Ω : En n → ℂ} (h : AngularPart L Ω) {u : En n}
    (hu : ‖u‖ = 1) :
    ‖fderiv ℝ (homKer Ω) u‖ ≤
      L * ‖fderiv ℝ (fun w : En n ↦ (‖w‖ ^ n)⁻¹) u‖ +
        L * ‖fderiv ℝ (fun w : En n ↦ ‖w‖⁻¹ • w) u‖ := by
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  have hφu : ‖u‖⁻¹ • u = u := by simp [hu]
  have hψu : (‖u‖ ^ n)⁻¹ = (1 : ℝ) := by simp [hu]
  have hΩ : DifferentiableAt ℝ Ω (‖u‖⁻¹ • u) :=
    (h.smooth.differentiableOn (by simp)).differentiableAt (contDiffOn_homKer_aux3 hu0)
  have hφd : DifferentiableAt ℝ (fun w : En n ↦ ‖w‖⁻¹ • w) u :=
    (contDiffOn_homKer_aux1 hu0).differentiableAt (by simp)
  have hψd : DifferentiableAt ℝ (fun w : En n ↦ (‖w‖ ^ n)⁻¹) u :=
    (contDiffOn_homKer_aux2 hu0).differentiableAt (by simp)
  have hc := HasFDerivAt.comp u (f := fun w : En n ↦ ‖w‖⁻¹ • w) hΩ.hasFDerivAt hφd.hasFDerivAt
  have hd := Complex.ofRealCLM.hasFDerivAt.comp u hψd.hasFDerivAt
  have hprod := hc.mul hd
  have hK : HasFDerivAt (homKer Ω)
      (Ω (‖u‖⁻¹ • u) • (Complex.ofRealCLM.comp (fderiv ℝ (fun w : En n ↦ (‖w‖ ^ n)⁻¹) u)) +
        (((‖u‖ ^ n)⁻¹ : ℝ) : ℂ) •
          ((fderiv ℝ Ω (‖u‖⁻¹ • u)).comp (fderiv ℝ (fun w : En n ↦ ‖w‖⁻¹ • w) u))) u := by
    refine hprod.congr_of_eventuallyEq ?_
    filter_upwards [eventually_ne_nhds hu0] with w hw
    rw [homKer_smul_aux Ω hw]
    simp only [Pi.mul_apply, Function.comp_apply, Complex.ofRealCLM_apply]
  rw [hK.fderiv]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, hψu, hφu, Complex.ofReal_one, norm_one, one_mul]
  have hL1 : ‖Ω u‖ ≤ L := h.bound u hu
  have hL2 : ‖fderiv ℝ Ω u‖ ≤ L := h.dbound u hu
  have hL0 : 0 ≤ L := (norm_nonneg _).trans hL1
  gcongr
  · calc ‖Complex.ofRealCLM.comp (fderiv ℝ (fun w : En n ↦ (‖w‖ ^ n)⁻¹) u)‖
        ≤ ‖Complex.ofRealCLM‖ * ‖fderiv ℝ (fun w : En n ↦ (‖w‖ ^ n)⁻¹) u‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ = ‖fderiv ℝ (fun w : En n ↦ (‖w‖ ^ n)⁻¹) u‖ := by rw [Complex.ofRealCLM_norm, one_mul]
  · calc ‖(fderiv ℝ Ω u).comp (fderiv ℝ (fun w : En n ↦ ‖w‖⁻¹ • w) u)‖
        ≤ ‖fderiv ℝ Ω u‖ * ‖fderiv ℝ (fun w : En n ↦ ‖w‖⁻¹ • w) u‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ L * ‖fderiv ℝ (fun w : En n ↦ ‖w‖⁻¹ • w) u‖ := by gcongr

/-- `|D homKer Ω z| ≤ C |z|^(-n-1)` for `z ≠ 0`, with `C` depending on `n` and `L`. -/
private theorem norm_fderiv_homKer_le (n : ℕ) (L : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Ω : En n → ℂ, AngularPart L Ω → ∀ z : En n, z ≠ 0 →
      ‖fderiv ℝ (homKer Ω) z‖ ≤ C * ‖z‖ ^ (-(n : ℝ) - 1) := by
  -- `AngularPart L Ω` gives `AngularPart (max L 0) Ω`, so it suffices to treat `L ≥ 0`.
  suffices key : ∀ L : ℝ, 0 ≤ L → ∃ C : ℝ, 0 ≤ C ∧ ∀ Ω : En n → ℂ, AngularPart L Ω →
      ∀ z : En n, z ≠ 0 → ‖fderiv ℝ (homKer Ω) z‖ ≤ C * ‖z‖ ^ (-(n : ℝ) - 1) by
    obtain ⟨C, hC0, hC⟩ := key (max L 0) (le_max_right L 0)
    exact ⟨C, hC0, fun Ω h ↦ hC Ω ⟨h.smooth, fun z hz ↦ (h.bound z hz).trans (le_max_left _ _),
      fun z hz ↦ (h.dbound z hz).trans (le_max_left _ _), h.meanZero⟩⟩
  intro L hL
  obtain ⟨C₁, hC₁, hB₁⟩ := norm_fderiv_homKer_le_aux2 n
  obtain ⟨C₂, hC₂, hB₂⟩ := norm_fderiv_homKer_le_aux1 n
  refine ⟨(C₁ + C₂) * L, by positivity, fun Ω h w hw ↦ ?_⟩
  have hr : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hu : ‖‖w‖⁻¹ • w‖ = 1 := norm_homKer_le_aux hw
  have hdiff : DifferentiableAt ℝ (homKer Ω) (‖w‖⁻¹ • w) :=
    (contDiffOn_homKer_aux4 h (by rw [← norm_ne_zero_iff, hu]; exact one_ne_zero)).differentiableAt
      (by simp)
  have hunit : ‖fderiv ℝ (homKer Ω) (‖w‖⁻¹ • w)‖ ≤ (C₁ + C₂) * L := by
    refine (norm_fderiv_homKer_le_aux3 h hu).trans ?_
    calc L * ‖fderiv ℝ (fun w : En n ↦ (‖w‖ ^ n)⁻¹) (‖w‖⁻¹ • w)‖ +
          L * ‖fderiv ℝ (fun w : En n ↦ ‖w‖⁻¹ • w) (‖w‖⁻¹ • w)‖
        ≤ L * C₁ + L * C₂ := by
          gcongr
          · exact hB₁ _ hu
          · exact hB₂ _ hu
      _ = (C₁ + C₂) * L := by ring
  have hfunz : ∀ z : En n, homKer Ω z = (((‖w‖ ^ n)⁻¹ : ℝ) : ℂ) * homKer Ω (‖w‖⁻¹ • z) := by
    intro z
    rw [homKer_smul Ω (inv_pos.mpr hr) z, ← mul_assoc, ← Complex.ofReal_mul, inv_pow, inv_inv,
      inv_mul_cancel₀ (pow_ne_zero _ hr.ne'), Complex.ofReal_one, one_mul]
  have hcomp : HasFDerivAt (fun z : En n ↦ homKer Ω (‖w‖⁻¹ • z))
      ((fderiv ℝ (homKer Ω) (‖w‖⁻¹ • w)).comp (‖w‖⁻¹ • ContinuousLinearMap.id ℝ (En n))) w :=
    hdiff.hasFDerivAt.comp w ((hasFDerivAt_id w).const_smul ‖w‖⁻¹)
  have hK : HasFDerivAt (homKer Ω) ((((‖w‖ ^ n)⁻¹ : ℝ) : ℂ) •
      ((fderiv ℝ (homKer Ω) (‖w‖⁻¹ • w)).comp (‖w‖⁻¹ • ContinuousLinearMap.id ℝ (En n)))) w := by
    have h2 := hcomp.const_mul (((‖w‖ ^ n)⁻¹ : ℝ) : ℂ)
    exact h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ hfunz z)
  rw [hK.fderiv, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  calc (‖w‖ ^ n)⁻¹ * ‖(fderiv ℝ (homKer Ω) (‖w‖⁻¹ • w)).comp
        (‖w‖⁻¹ • ContinuousLinearMap.id ℝ (En n))‖
      ≤ (‖w‖ ^ n)⁻¹ * (((C₁ + C₂) * L) * ‖w‖⁻¹) := by
        have hCL : 0 ≤ (C₁ + C₂) * L := by positivity
        have hid : ‖‖w‖⁻¹ • ContinuousLinearMap.id ℝ (En n)‖ ≤ ‖w‖⁻¹ := by
          rw [norm_smul, norm_inv, norm_norm]
          exact mul_le_of_le_one_right (by positivity) ContinuousLinearMap.norm_id_le
        gcongr
        exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul hunit hid (norm_nonneg _) hCL)
    _ = (C₁ + C₂) * L * ‖w‖ ^ (-(n : ℝ) - 1) := by
        rw [show (-(n : ℝ) - 1) = -((n + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_neg hr.le,
          Real.rpow_natCast, pow_succ, mul_inv]
        ring

/-- The mean value bound `|homKer Ω (x - y) - homKer Ω x| ≤ C |y| |x|^(-n-1)` for `|x| > 2 |y|`. -/
theorem norm_homKer_sub_le (n : ℕ) (L : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Ω : En n → ℂ, AngularPart L Ω → ∀ x y : En n, 2 * ‖y‖ < ‖x‖ →
      ‖homKer Ω (x - y) - homKer Ω x‖ ≤ C * ‖y‖ * ‖x‖ ^ (-(n : ℝ) - 1) := by
  obtain ⟨C, hC0, hC⟩ := norm_fderiv_homKer_le n L
  refine ⟨C * (2 : ℝ) ^ ((n : ℝ) + 1), by positivity, fun Ω h x y hxy ↦ ?_⟩
  have hx0 : 0 < ‖x‖ := lt_of_le_of_lt (by positivity) hxy
  have hdiffK : ∀ w : En n, w ≠ 0 → DifferentiableAt ℝ (homKer Ω) w := fun w hw ↦
    ((contDiffOn_homKer h).differentiableOn (by simp)).differentiableAt (isOpen_ne.mem_nhds hw)
  have hseg : ∀ w ∈ segment ℝ x (x - y), ‖x‖ / 2 ≤ ‖w‖ := by
    intro w hw
    rw [segment_eq_image'] at hw
    obtain ⟨θ, hθ, rfl⟩ := hw
    have hθy : ‖θ • y‖ ≤ ‖y‖ := by
      rw [norm_smul, Real.norm_of_nonneg hθ.1]
      exact mul_le_of_le_one_left (norm_nonneg _) hθ.2
    have hrew : x + θ • (x - y - x) = x - θ • y := by
      rw [sub_sub_cancel_left, smul_neg, ← sub_eq_add_neg]
    change ‖x‖ / 2 ≤ ‖x + θ • (x - y - x)‖
    rw [hrew]
    calc ‖x‖ / 2 ≤ ‖x‖ - ‖θ • y‖ := by linarith
      _ ≤ ‖x - θ • y‖ := norm_sub_norm_le _ _
  have hw0 : ∀ w ∈ segment ℝ x (x - y), w ≠ 0 := by
    intro w hw h0
    have := hseg w hw
    rw [h0, norm_zero] at this
    linarith
  have hbound : ∀ w ∈ segment ℝ x (x - y),
      ‖fderiv ℝ (homKer Ω) w‖ ≤ C * (‖x‖ / 2) ^ (-(n : ℝ) - 1) := by
    intro w hw
    refine (hC Ω h w (hw0 w hw)).trans ?_
    have hexp : (-(n : ℝ) - 1) ≤ 0 := by linarith
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (half_pos hx0) (hseg w hw) hexp) hC0
  have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le (fun w hw ↦ hdiffK w (hw0 w hw))
    hbound (convex_segment x (x - y)) (left_mem_segment ℝ x (x - y)) (right_mem_segment ℝ x (x - y))
  rw [sub_sub_cancel_left, norm_neg] at hmv
  refine hmv.trans (le_of_eq ?_)
  have he : (2 : ℝ) ^ (-(n : ℝ) - 1) = ((2 : ℝ) ^ ((n : ℝ) + 1))⁻¹ := by cas
  rw [Real.div_rpow hx0.le zero_le_two, he]
  field_simp

/-- The derivative of the radial function `w ↦ ψ |w|`, for `ψ` supported in `[1/2, 4]`. -/
private theorem integral_fderiv_mul_radial_aux1 {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (hsupp : tsupport ψ ⊆ Set.Icc (1 / 2) 4) (z v : En n) :
    DifferentiableAt ℝ (fun w : En n ↦ (ψ ‖w‖ : ℂ)) z ∧
      fderiv ℝ (fun w : En n ↦ (ψ ‖w‖ : ℂ)) z v =
        ((deriv ψ ‖z‖ * (inner ℝ z v / ‖z‖) : ℝ) : ℂ) := by
  by_cases hz : z = 0
  · subst hz
    have h0 : HasFDerivAt (fun w : En n ↦ (ψ ‖w‖ : ℂ)) (0 : En n →L[ℝ] ℂ) 0 := by
      refine (hasFDerivAt_const (0 : ℂ) (0 : En n)).congr_of_eventuallyEq ?_
      filter_upwards [Metric.ball_mem_nhds (0 : En n) (by norm_num : (0 : ℝ) < 1 / 2)] with w hw
      have hw' : ‖w‖ ∉ tsupport ψ := fun h ↦ by
        have := (hsupp h).1
        rw [mem_ball_zero_iff] at hw
        linarith
      change (ψ ‖w‖ : ℂ) = 0
      rw [image_eq_zero_of_notMem_tsupport hw', Complex.ofReal_zero]
    refine ⟨h0.differentiableAt, ?_⟩
    rw [h0.fderiv]
    simp
  · have hnsq := (hasStrictFDerivAt_norm_sq z).hasFDerivAt.sqrt
      (pow_ne_zero 2 (norm_ne_zero_iff.mpr hz))
    have hfun : (fun w : En n ↦ √(‖w‖ ^ 2)) = fun w ↦ ‖w‖ :=
      funext fun w ↦ Real.sqrt_sq (norm_nonneg w)
    rw [hfun] at hnsq
    have hψ' : HasDerivAt ψ (deriv ψ ‖z‖) ‖z‖ := ((hψ.differentiable (by simp)) _).hasDerivAt
    have h3 := Complex.ofRealCLM.hasFDerivAt.comp z (hψ'.comp_hasFDerivAt z hnsq)
    refine ⟨h3.differentiableAt, ?_⟩
    change (fderiv ℝ (⇑Complex.ofRealCLM ∘ ψ ∘ norm) z) v = _
    rw [h3.fderiv]
    simp only [ContinuousLinearMap.comp_apply, smul_apply,
      Complex.ofRealCLM_apply, innerSL_apply_apply, smul_eq_mul, Real.sqrt_sq (norm_nonneg z),
      two_nsmul, add_apply]
    push_cast
    field_simp
    ring

/-- Integration by parts against a radial bump: `∫ DF z v ψ |z| = -∫ F z ψ' |z| ⟨z, v⟩ / |z|` for
`F` `C^1` away from the origin and `ψ` `C^1` supported in `[1/2, 4]`. -/
private theorem integral_fderiv_mul_radial {F : En n → ℂ} (hF : ContDiffOn ℝ 1 F {z : En n | z ≠ 0})
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) (hsupp : tsupport ψ ⊆ Set.Icc (1 / 2) 4) (v : En n) :
    ∫ z, fderiv ℝ F z v * (ψ ‖z‖ : ℂ) =
      -∫ z, F z * ((deriv ψ ‖z‖ * (inner ℝ z v / ‖z‖) : ℝ) : ℂ) := by
  have hA := fun z ↦ integral_fderiv_mul_radial_aux1 (n := n) hψ hsupp z v
  have hKc : IsCompact ({z : En n | 1 / 2 ≤ ‖z‖} ∩ closedBall 0 4) :=
    (isCompact_closedBall (0 : En n) 4).inter_left (isClosed_le continuous_const continuous_norm)
  have hK0 : ∀ z ∈ ({z : En n | 1 / 2 ≤ ‖z‖} ∩ closedBall 0 4), z ≠ 0 := by
    intro z hz h0
    have := hz.1
    rw [mem_ofPred_eq, h0, norm_zero] at this
    linarith
  have hnK : ∀ z : En n, z ∉ ({z : En n | 1 / 2 ≤ ‖z‖} ∩ closedBall 0 4) → ‖z‖ ∉ tsupport ψ := by
    intro z hz h
    exact hz ⟨(hsupp h).1, mem_closedBall_zero_iff.mpr (hsupp h).2⟩
  have hψK : ∀ z : En n, z ∉ ({z : En n | 1 / 2 ≤ ‖z‖} ∩ closedBall 0 4) → ψ ‖z‖ = 0 :=
    fun z hz ↦ image_eq_zero_of_notMem_tsupport (hnK z hz)
  have hψ'K : ∀ z : En n, z ∉ ({z : En n | 1 / 2 ≤ ‖z‖} ∩ closedBall 0 4) → deriv ψ ‖z‖ = 0 := by
    intro z hz
    have : ψ =ᶠ[𝓝 ‖z‖] fun _ ↦ 0 := notMem_tsupport_iff_eventuallyEq.mp (hnK z hz)
    rw [this.deriv_eq, deriv_const]
  have hint : ∀ φ : En n → ℂ, (∀ z, z ∉ ({z : En n | 1 / 2 ≤ ‖z‖} ∩ closedBall 0 4) → φ z = 0) →
      ContinuousOn φ ({z : En n | 1 / 2 ≤ ‖z‖} ∩ closedBall 0 4) → Integrable φ volume := by
    intro φ h0 hc
    have hs : Function.support φ ⊆ ({z : En n | 1 / 2 ≤ ‖z‖} ∩ closedBall 0 4) :=
      fun z hz ↦ by_contra fun h ↦ hz (h0 z h)
    exact (integrableOn_iff_integrable_of_support_subset hs).mp (hc.integrableOn_compact hKc)
  have hFc : ContinuousOn F ({z : En n | 1 / 2 ≤ ‖z‖} ∩ closedBall 0 4) :=
    hF.continuousOn.mono fun z hz ↦ hK0 z hz
  have hF'c : ContinuousOn (fun z ↦ fderiv ℝ F z v) ({z : En n | 1 / 2 ≤ ‖z‖} ∩ closedBall 0 4) :=
    ((hF.continuousOn_fderiv_of_isOpen isOpen_ne le_rfl).mono fun z hz ↦ hK0 z hz).clm_apply
      continuousOn_const
  have hΨc : Continuous (fun w : En n ↦ (ψ ‖w‖ : ℂ)) :=
    Complex.continuous_ofReal.comp (hψ.continuous.comp continuous_norm)
  have hΨ'c : ContinuousOn (fun z ↦ fderiv ℝ (fun w : En n ↦ (ψ ‖w‖ : ℂ)) z v)
      ({z : En n | 1 / 2 ≤ ‖z‖} ∩ closedBall 0 4) := by
    have hform : ContinuousOn (fun z : En n ↦ ((deriv ψ ‖z‖ * (inner ℝ z v / ‖z‖) : ℝ) : ℂ))
        ({z : En n | 1 / 2 ≤ ‖z‖} ∩ closedBall 0 4) := by
      refine Complex.continuous_ofReal.comp_continuousOn ?_
      refine (((hψ.continuous_deriv le_rfl).comp continuous_norm).continuousOn).mul ?_
      exact (continuous_id.inner continuous_const).continuousOn.div continuous_norm.continuousOn
        fun z hz ↦ norm_ne_zero_iff.mpr (hK0 z hz)
    exact hform.congr fun z _ ↦ (hA z).2
  have hI1 : Integrable (fun z ↦ fderiv ℝ (fun w : En n ↦ (ψ ‖w‖ : ℂ)) z v * F z) volume :=
    hint _ (fun z hz ↦ by rw [(hA z).2, hψ'K z hz]; simp) (hΨ'c.mul hFc)
  have hI2 : Integrable (fun z ↦ (ψ ‖z‖ : ℂ) * fderiv ℝ F z v) volume :=
    hint _ (fun z hz ↦ by rw [hψK z hz]; simp) (hΨc.continuousOn.mul hF'c)
  have hI3 : Integrable (fun z ↦ (ψ ‖z‖ : ℂ) * F z) volume :=
    hint _ (fun z hz ↦ by rw [hψK z hz]; simp) (hΨc.continuousOn.mul hFc)
  have htsupp : tsupport (fun w : En n ↦ (ψ ‖w‖ : ℂ)) ⊆
      ({z : En n | 1 / 2 ≤ ‖z‖} ∩ closedBall 0 4) := by
    refine closure_minimal (fun z hz ↦ by_contra fun h ↦ hz ?_) hKc.isClosed
    change (ψ ‖z‖ : ℂ) = 0
    rw [hψK z h, Complex.ofReal_zero]
  have hmain := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (v := v)
    (f := fun w : En n ↦ (ψ ‖w‖ : ℂ)) (g := F) hI1 hI2 hI3 (fun z _ ↦ (hA z).1)
    (fun z hz ↦ (hF.differentiableOn (by simp)).differentiableAt
      (isOpen_ne.mem_nhds (hK0 z (htsupp hz))))
  calc ∫ z, fderiv ℝ F z v * (ψ ‖z‖ : ℂ) = ∫ z, (ψ ‖z‖ : ℂ) * fderiv ℝ F z v := by cas
    _ = -∫ z, fderiv ℝ (fun w : En n ↦ (ψ ‖w‖ : ℂ)) z v * F z := hmain
    _ = -∫ z, F z * ((deriv ψ ‖z‖ * (inner ℝ z v / ‖z‖) : ℝ) : ℂ) := by
        congr 2; funext z; rw [(hA z).2, mul_comm]

/-- A function homogeneous of degree `-n` integrates to zero against `ψ' |z| |z|` for a `C^1` bump
`ψ` supported in `[1/2, 4]`, since the integral reduces to `∫_0^∞ ψ'(r) dr`. -/
private theorem integral_homogeneous_mul_radialDeriv_eq_zero {h : En n → ℂ}
    (hh : ContinuousOn h {z : En n | z ≠ 0})
    (hhom : ∀ z : En n, z ≠ 0 → ∀ t : ℝ, 0 < t → h (t • z) = (((t ^ n)⁻¹ : ℝ) : ℂ) * h z)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) (hsupp : tsupport ψ ⊆ Set.Icc (1 / 2) 4) :
    ∫ z, h z * ((deriv ψ ‖z‖ * ‖z‖ : ℝ) : ℂ) = 0 := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have hz : ∀ z : En 0, h z * ((deriv ψ ‖z‖ * ‖z‖ : ℝ) : ℂ) = 0 := fun z ↦ by
      have : ‖z‖ = 0 := by rw [EuclideanSpace.norm_eq]; simp
      rw [this]; simp
    simp_rw [hz]
    simp
  · have : Nontrivial (En n) :=
      Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; exact hn)
    have hψc : HasCompactSupport ψ :=
      HasCompactSupport.of_support_subset_isCompact isCompact_Icc
        ((subset_tsupport ψ).trans hsupp)
    have hψ0 : ψ 0 = 0 := image_eq_zero_of_notMem_tsupport fun h0 ↦ by grind
    have hψlim : Tendsto ψ atTop (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (4 : ℝ)] with r hr
      exact (image_eq_zero_of_notMem_tsupport fun h0 ↦ by have := (hsupp h0).2; linarith).symm
    have hrad : ∫ r in Ioi (0 : ℝ), ((deriv ψ r : ℝ) : ℂ) = 0 := by
      rw [integral_complex_ofReal, integral_Ioi_of_hasDerivAt_of_tendsto'
        (fun x _ ↦ ((hψ.differentiable (by simp)) x).hasDerivAt)
        (((hψ.continuous_deriv le_rfl).integrable_of_hasCompactSupport hψc.deriv).integrableOn)
          hψlim,
        hψ0, sub_zero, Complex.ofReal_zero]
    have S1 : ∫ z, h z * ((deriv ψ ‖z‖ * ‖z‖ : ℝ) : ℂ) =
        ∫ x : (({0} : Set (En n))ᶜ : Set (En n)), h x.val * ((deriv ψ ‖x.val‖ * ‖x.val‖ : ℝ) : ℂ)
          ∂((volume : Measure (En n)).comap Subtype.val) := by
      rw [integral_subtype_comap (measurableSet_singleton _).compl
        (fun z : En n ↦ h z * ((deriv ψ ‖z‖ * ‖z‖ : ℝ) : ℂ)), restrict_compl_singleton]
    have S2 := ((volume : Measure (En n)).measurePreserving_homeomorphUnitSphereProd).integral_comp
      (Homeomorph.measurableEmbedding _)
      (fun y : sphere (0 : En n) 1 × Ioi (0 : ℝ) ↦
        h ((homeomorphUnitSphereProd (En n)).symm y).val *
          ((deriv ψ ‖((homeomorphUnitSphereProd (En n)).symm y).val‖ *
            ‖((homeomorphUnitSphereProd (En n)).symm y).val‖ : ℝ) : ℂ))
    simp only [Homeomorph.symm_apply_apply] at S2
    rw [S1, S2, finrank_euclideanSpace_fin]
    have S3 : ∀ y : sphere (0 : En n) 1 × Ioi (0 : ℝ),
        h ((homeomorphUnitSphereProd (En n)).symm y).val *
          ((deriv ψ ‖((homeomorphUnitSphereProd (En n)).symm y).val‖ *
            ‖((homeomorphUnitSphereProd (En n)).symm y).val‖ : ℝ) : ℂ) =
        h (y.1 : En n) * ((((y.2 : ℝ) ^ n)⁻¹ * (deriv ψ y.2 * y.2) : ℝ) : ℂ) := by
      intro y
      have hr : 0 < (y.2 : ℝ) := y.2.property
      have hω : (y.1 : En n) ≠ 0 := ne_zero_of_mem_sphere one_ne_zero y.1
      rw [homeomorphUnitSphereProd_symm_apply_coe, hhom _ hω _ hr, norm_smul,
        Real.norm_of_nonneg hr.le, norm_eq_of_mem_sphere y.1, mul_one, Complex.ofReal_mul]
      push_cast
      ring
    simp_rw [S3]
    rw [integral_prod_mul (μ := (volume : Measure (En n)).toSphere)
      (f := fun (u : sphere (0 : En n) 1) ↦ h (u : En n))
      (g := fun (r : Ioi (0 : ℝ)) ↦ ((((r : ℝ) ^ n)⁻¹ * (deriv ψ r * r) : ℝ) : ℂ))]
    have S4 : ∫ r : Ioi (0 : ℝ), ((((r : ℝ) ^ n)⁻¹ * (deriv ψ r * r) : ℝ) : ℂ)
        ∂(Measure.volumeIoiPow (n - 1)) = 0 := by
      simp only [Measure.volumeIoiPow, ENNReal.ofReal]
      rw [integral_withDensity_eq_integral_smul (measurable_subtypeVal.pow_const _).real_toNNReal,
        integral_subtype_comap measurableSet_Ioi
          (fun a : ℝ ↦ (a ^ (n - 1)).toNNReal • (((a ^ n)⁻¹ * (deriv ψ a * a) : ℝ) : ℂ)),
        setIntegral_congr_fun measurableSet_Ioi (g := fun a : ℝ ↦
          ((deriv ψ a : ℝ) : ℂ)) fun a ha ↦ ?_]
      · exact hrad
      · have ha' : 0 < a := ha
        rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg ha'.le _), Complex.real_smul,
          ← Complex.ofReal_mul]
        congr 1
        have : a ^ (n - 1) * a = a ^ n := by rw [← pow_succ, Nat.sub_add_cancel hn]
        field_simp
        rw [← this]
        ring
    rw [S4, mul_zero]

/-- For `F` homogeneous of degree `1 - n` and `C^1` away from the origin, `∫ DF z v ψ |z| dz = 0`
for every `C^1` bump `ψ` supported in `[1/2, 4]`. -/
private theorem shell_integral_fderiv_homogeneous_eq_zero_aux1 {F : En n → ℂ}
    (hF : ContDiffOn ℝ 1 F {z : En n | z ≠ 0})
    (hhom : ∀ z : En n, z ≠ 0 → ∀ t : ℝ, 0 < t → F (t • z) = (t ^ (1 - (n : ℝ)) : ℝ) • F z)
    (v : En n) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) (hsupp : tsupport ψ ⊆ Set.Icc (1 / 2) 4) :
    ∫ z, fderiv ℝ F z v * (ψ ‖z‖ : ℂ) = 0 := by
  rw [integral_fderiv_mul_radial hF hψ hsupp v, neg_eq_zero]
  have hpt : ∀ z : En n, F z * ((deriv ψ ‖z‖ * (inner ℝ z v / ‖z‖) : ℝ) : ℂ) =
      (F z * ((inner ℝ z v / ‖z‖ ^ 2 : ℝ) : ℂ)) * ((deriv ψ ‖z‖ * ‖z‖ : ℝ) : ℂ) := by
    intro z
    by_cases hz : z = 0
    · subst hz; simp
    · have hz' : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
      rw [mul_assoc, ← Complex.ofReal_mul]
      congr 2
      field_simp
  simp_rw [hpt]
  refine integral_homogeneous_mul_radialDeriv_eq_zero ?_ ?_ hψ hsupp
  · refine hF.continuousOn.mul (Complex.continuous_ofReal.comp_continuousOn ?_)
    exact (continuous_id.inner continuous_const).continuousOn.div
        (continuous_norm.pow 2).continuousOn
      fun z hz ↦ pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)
  · intro z hz t ht
    rw [hhom z hz t ht, norm_smul, Real.norm_of_nonneg ht.le, inner_smul_left]
    simp only [Complex.real_smul, conj_trivial]
    have hz' : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
    have ht' : t ≠ 0 := ht.ne'
    have hpow : (t ^ (1 - (n : ℝ)) : ℝ) * t⁻¹ = (t ^ n)⁻¹ := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add ht, show (1 - (n : ℝ)) + (-1) = -(n : ℝ) by ring,
        Real.rpow_neg ht.le, Real.rpow_natCast]
    rw [show ((t * inner ℝ z v / (t * ‖z‖) ^ 2 : ℝ) : ℂ) =
        ((t⁻¹ : ℝ) : ℂ) * ((inner ℝ z v / ‖z‖ ^ 2 : ℝ) : ℂ) by
      rw [← Complex.ofReal_mul]; congr 1; field_simp]
    rw [← hpow, Complex.ofReal_mul]
    ring

/-- The smooth bumps `smoothTransition ((k + 1)(r - 1)) smoothTransition ((k + 1)(2 - r))`: `C^1`,
supported in `[1/2, 4]`, with values in `[0, 1]` and zero off `(1, 2)`. -/
private theorem shell_integral_fderiv_homogeneous_eq_zero_aux2 (k : ℕ) :
    ContDiff ℝ 1 (fun r : ℝ ↦ Real.smoothTransition (((k : ℝ) + 1) * (r - 1)) *
        Real.smoothTransition (((k : ℝ) + 1) * (2 - r))) ∧
      tsupport (fun r : ℝ ↦ Real.smoothTransition (((k : ℝ) + 1) * (r - 1)) *
        Real.smoothTransition (((k : ℝ) + 1) * (2 - r))) ⊆ Set.Icc (1 / 2) 4 ∧
      (∀ r : ℝ, 0 ≤ Real.smoothTransition (((k : ℝ) + 1) * (r - 1)) *
          Real.smoothTransition (((k : ℝ) + 1) * (2 - r)) ∧
        Real.smoothTransition (((k : ℝ) + 1) * (r - 1)) *
          Real.smoothTransition (((k : ℝ) + 1) * (2 - r)) ≤ 1) ∧
      (∀ r : ℝ, r ∉ Set.Ioo (1 : ℝ) 2 → Real.smoothTransition (((k : ℝ) + 1) * (r - 1)) *
          Real.smoothTransition (((k : ℝ) + 1) * (2 - r)) = 0) := by
  have hzero : ∀ r : ℝ, r ∉ Set.Ioo (1 : ℝ) 2 → Real.smoothTransition (((k : ℝ) + 1) * (r - 1)) *
      Real.smoothTransition (((k : ℝ) + 1) * (2 - r)) = 0 := by
    intro r hr
    rw [mem_Ioo, not_and_or, not_lt, not_lt] at hr
    rcases hr with hr | hr
    · rw [Real.smoothTransition.zero_of_nonpos
          (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)), zero_mul]
    · rw [Real.smoothTransition.zero_of_nonpos (x := ((k : ℝ) + 1) * (2 - r))
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)), mul_zero]
  refine ⟨?_, ?_, fun r ↦ ⟨?_, ?_⟩, hzero⟩
  · exact (Real.smoothTransition.contDiff.comp
        (contDiff_const.mul (contDiff_id.sub contDiff_const))).mul
      (Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_const.sub contDiff_id)))
  · have hsup : Function.support (fun r : ℝ ↦ Real.smoothTransition (((k : ℝ) + 1) * (r - 1)) *
        Real.smoothTransition (((k : ℝ) + 1) * (2 - r))) ⊆ Set.Icc 1 2 := by
      intro r hr
      by_contra h
      exact hr (hzero r fun h' ↦ h (Ioo_subset_Icc_self h'))
    refine (closure_minimal hsup isClosed_Icc).trans (Icc_subset_Icc (by norm_num) (by norm_num))
  · exact mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
  · exact (mul_le_of_le_one_left (Real.smoothTransition.nonneg _)
        (Real.smoothTransition.le_one _)).trans (Real.smoothTransition.le_one _)

/-- These bumps are eventually one at each `r ∈ (1, 2)`. -/
private theorem shell_integral_fderiv_homogeneous_eq_zero_aux3 {r : ℝ}
    (hr : r ∈ Set.Ioo (1 : ℝ) 2) :
    ∀ᶠ k : ℕ in atTop, Real.smoothTransition (((k : ℝ) + 1) * (r - 1)) *
        Real.smoothTransition (((k : ℝ) + 1) * (2 - r)) = 1 := by
  have h1 : 0 < r - 1 := by linarith [hr.1]
  have h2 : 0 < 2 - r := by linarith [hr.2]
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop
    (max (1 / (r - 1)) (1 / (2 - r)))] with k hk
  have hk1 : 1 / (r - 1) ≤ k := (le_max_left _ _).trans hk
  have hk2 : 1 / (2 - r) ≤ k := (le_max_right _ _).trans hk
  rw [div_le_iff₀ h1] at hk1
  rw [div_le_iff₀ h2] at hk2
  rw [Real.smoothTransition.one_of_one_le (by nlinarith),
    Real.smoothTransition.one_of_one_le (by nlinarith), mul_one]

/-- The derivative of a function homogeneous of degree `1 - n` has integral zero over the shell
`1 < |z| < 2`, by letting the bumps increase to the indicator of the shell. -/
theorem shell_integral_fderiv_homogeneous_eq_zero {F : En n → ℂ}
    (hF : ContDiffOn ℝ 1 F {z : En n | z ≠ 0})
    (hhom : ∀ z : En n, z ≠ 0 → ∀ t : ℝ, 0 < t → F (t • z) = (t ^ (1 - (n : ℝ)) : ℝ) • F z)
    (v : En n) :
    ∫ z in {z : En n | 1 < ‖z‖ ∧ ‖z‖ < 2}, fderiv ℝ F z v = 0 := by
  classical
  have hKc : IsCompact ({z : En n | 1 ≤ ‖z‖} ∩ closedBall 0 2) :=
    (isCompact_closedBall (0 : En n) 2).inter_left (isClosed_le continuous_const continuous_norm)
  have hKm : MeasurableSet ({z : En n | 1 ≤ ‖z‖} ∩ closedBall 0 2) := hKc.measurableSet
  have hSm : MeasurableSet {z : En n | 1 < ‖z‖ ∧ ‖z‖ < 2} :=
    ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)).measurableSet
  have hK0 : ∀ z ∈ ({z : En n | 1 ≤ ‖z‖} ∩ closedBall 0 2), z ≠ 0 := by
    intro z hz h0
    have := hz.1
    rw [mem_ofPred_eq, h0, norm_zero] at this
    linarith
  have hF'c : ContinuousOn (fun z ↦ fderiv ℝ F z v) ({z : En n | 1 ≤ ‖z‖} ∩ closedBall 0 2) :=
    ((hF.continuousOn_fderiv_of_isOpen isOpen_ne le_rfl).mono fun z hz ↦ hK0 z hz).clm_apply
      continuousOn_const
  have hzero : ∀ k : ℕ, ∫ z, fderiv ℝ F z v *
      ((Real.smoothTransition (((k : ℝ) + 1) * (‖z‖ - 1)) *
        Real.smoothTransition (((k : ℝ) + 1) * (2 - ‖z‖)) : ℝ) : ℂ) = 0 := fun k ↦
    shell_integral_fderiv_homogeneous_eq_zero_aux1 hF hhom v
      (shell_integral_fderiv_homogeneous_eq_zero_aux2 k).1
      (shell_integral_fderiv_homogeneous_eq_zero_aux2 k).2.1
  have hoff : ∀ (k : ℕ) (z : En n), z ∉ ({z : En n | 1 ≤ ‖z‖} ∩ closedBall 0 2) →
      Real.smoothTransition (((k : ℝ) + 1) * (‖z‖ - 1)) *
        Real.smoothTransition (((k : ℝ) + 1) * (2 - ‖z‖)) = 0 := by
    intro k z hz
    refine (shell_integral_fderiv_homogeneous_eq_zero_aux2 k).2.2.2 ‖z‖ fun h ↦ hz ?_
    exact ⟨le_of_lt h.1, mem_closedBall_zero_iff.mpr h.2.le⟩
  have hlim := tendsto_integral_of_dominated_convergence (μ := volume)
    (F := fun (k : ℕ) (z : En n) ↦ fderiv ℝ F z v *
      ((Real.smoothTransition (((k : ℝ) + 1) * (‖z‖ - 1)) *
        Real.smoothTransition (((k : ℝ) + 1) * (2 - ‖z‖)) : ℝ) : ℂ))
    (f := {z : En n | 1 < ‖z‖ ∧ ‖z‖ < 2}.indicator fun z ↦ fderiv ℝ F z v)
    (({z : En n | 1 ≤ ‖z‖} ∩ closedBall 0 2).indicator fun z ↦ ‖fderiv ℝ F z v‖) ?_ ?_ ?_ ?_
  · rw [integral_indicator hSm] at hlim
    exact tendsto_nhds_unique (by simp_rw [hzero]; exact tendsto_const_nhds) hlim |>.symm
  · intro k
    have hcont : ContinuousOn (fun z : En n ↦ fderiv ℝ F z v *
        ((Real.smoothTransition (((k : ℝ) + 1) * (‖z‖ - 1)) *
          Real.smoothTransition (((k : ℝ) + 1) * (2 - ‖z‖)) : ℝ) : ℂ))
        ({z : En n | 1 ≤ ‖z‖} ∩ closedBall 0 2) :=
      hF'c.mul ((Complex.continuous_ofReal.comp
        ((shell_integral_fderiv_homogeneous_eq_zero_aux2 k).1.continuous.comp
          continuous_norm)).continuousOn)
    have h1 := (aestronglyMeasurable_indicator_iff hKm (μ := volume)).mpr
      (hcont.aestronglyMeasurable hKm)
    refine h1.congr (ae_of_all _ fun z ↦ ?_)
    simp only [Set.indicator_apply]
    split_ifs with hz
    · rfl
    · rw [hoff k z hz]; simp
  · exact ((hF'c.integrableOn_compact hKc).integrable_indicator hKm).norm.congr
      (ae_of_all _ fun z ↦ norm_indicator_eq_indicator_norm _ _)
  · intro k
    refine ae_of_all _ fun z ↦ ?_
    simp only [Set.indicator_apply]
    split_ifs with hz
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg
        ((shell_integral_fderiv_homogeneous_eq_zero_aux2 k).2.2.1 ‖z‖).1]
      exact mul_le_of_le_one_right (norm_nonneg _)
        ((shell_integral_fderiv_homogeneous_eq_zero_aux2 k).2.2.1 ‖z‖).2
    · rw [hoff k z hz]; simp
  · refine ae_of_all _ fun z ↦ ?_
    simp only [Set.indicator_apply, mem_ofPred_eq]
    split_ifs with hz
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [shell_integral_fderiv_homogeneous_eq_zero_aux3 (r := ‖z‖) hz] with k hk
      rw [hk]; simp
    · have : ∀ k : ℕ, Real.smoothTransition (((k : ℝ) + 1) * (‖z‖ - 1)) *
          Real.smoothTransition (((k : ℝ) + 1) * (2 - ‖z‖)) = 0 := fun k ↦
        (shell_integral_fderiv_homogeneous_eq_zero_aux2 k).2.2.2 ‖z‖ hz
      simp_rw [this]
      simp

/-- `∫_{a ≤ |x| ≤ b} |x|^(-n) dx ≤ (b / a)^n |B_1|`. -/
private theorem lintegral_shell_rpow_le (n : ℕ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫⁻ x in {x : En n | a ≤ ‖x‖ ∧ ‖x‖ ≤ b}, ENNReal.ofReal (‖x‖ ^ (-(n : ℝ))) ≤
      ENNReal.ofReal ((b / a) ^ n) * volume (ball (0 : En n) 1) := by
  have hS : MeasurableSet {x : En n | a ≤ ‖x‖ ∧ ‖x‖ ≤ b} :=
    ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)).measurableSet
  calc ∫⁻ x in {x : En n | a ≤ ‖x‖ ∧ ‖x‖ ≤ b}, ENNReal.ofReal (‖x‖ ^ (-(n : ℝ)))
      ≤ ∫⁻ _ in {x : En n | a ≤ ‖x‖ ∧ ‖x‖ ≤ b}, ENNReal.ofReal (a ^ (-(n : ℝ))) := by
        refine setLIntegral_mono' hS fun x hx ↦ ENNReal.ofReal_le_ofReal ?_
        exact Real.rpow_le_rpow_of_nonpos ha hx.1 (neg_nonpos.mpr (Nat.cast_nonneg n))
    _ = ENNReal.ofReal (a ^ (-(n : ℝ))) * volume {x : En n | a ≤ ‖x‖ ∧ ‖x‖ ≤ b} :=
        setLIntegral_const _ _
    _ ≤ ENNReal.ofReal (a ^ (-(n : ℝ))) * volume (closedBall (0 : En n) b) :=
        mul_le_mul_right (measure_mono fun x hx ↦ mem_closedBall_zero_iff.mpr (And.right hx)) _
    _ = ENNReal.ofReal (a ^ (-(n : ℝ))) *
        (ENNReal.ofReal (b ^ n) * volume (ball (0 : En n) 1)) := by
        rw [Measure.addHaar_closedBall _ _ (ha.le.trans hab), finrank_euclideanSpace_fin]
    _ = ENNReal.ofReal ((b / a) ^ n) * volume (ball (0 : En n) 1) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        rw [Real.rpow_neg ha.le, Real.rpow_natCast, div_pow, div_eq_inv_mul]

/-- `∫_{|x| > a} |x|^(-n-1) dx ≤ C / a`. -/
theorem lintegral_compl_ball_rpow_le (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : ℝ, 0 < a →
      ∫⁻ x in {x : En n | a < ‖x‖}, ENNReal.ofReal (‖x‖ ^ (-(n : ℝ) - 1)) ≤
        ENNReal.ofReal (C / a) := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · refine ⟨0, le_rfl, fun a ha ↦ ?_⟩
    subst hn
    have hempty : {x : En 0 | a < ‖x‖} = ∅ := by
      ext x
      have hx : ‖x‖ = 0 := by rw [EuclideanSpace.norm_eq]; simp
      simp only [mem_ofPred_eq, hx, mem_empty_iff_false, iff_false, not_lt]
      exact ha.le
    rw [hempty, Measure.restrict_empty, lintegral_zero_measure]
    exact bot_le
  · have : Nontrivial (En n) :=
      Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; exact hn)
    refine ⟨n * (volume (ball (0 : En n) 1)).toReal, by positivity, fun a ha ↦ ?_⟩
    set g : ℝ → ℝ := fun s ↦ (Ioi a).indicator (fun s ↦ s ^ (-(n : ℝ) - 1)) s with hg
    have hg_nn : ∀ s, 0 ≤ g s := fun s ↦ by
      simp only [hg, Set.indicator_apply, mem_Ioi]
      split_ifs with h
      · exact Real.rpow_nonneg (ha.le.trans h.le) _
      · exact le_rfl
    have hpt : ∀ y ∈ Ioi a, y ^ (n - 1) • g y = y ^ (-(2 : ℝ)) := by
      intro y hy
      have hy0 : 0 < y := ha.trans hy
      simp only [hg, Set.indicator_of_mem hy, smul_eq_mul]
      rw [← Real.rpow_natCast y (n - 1), ← Real.rpow_add hy0, Nat.cast_sub hn, Nat.cast_one]
      congr 1
      ring
    have hzero : ∀ y, y ∉ Ioi a → y ^ (n - 1) • g y = 0 := by
      intro y hy
      simp only [hg, Set.indicator_of_notMem hy, smul_zero]
    have h1 : ∫⁻ x in {x : En n | a < ‖x‖}, ENNReal.ofReal (‖x‖ ^ (-(n : ℝ) - 1)) =
        ∫⁻ x : En n, ENNReal.ofReal (g ‖x‖) := by
      rw [← lintegral_indicator (measurableSet_lt measurable_const measurable_norm)]
      refine lintegral_congr fun x ↦ ?_
      simp only [hg, Set.indicator_apply, mem_ofPred_eq, mem_Ioi]
      split_ifs <;> simp
    have hIoi : IntegrableOn (fun y : ℝ ↦ y ^ (n - 1) • g y) (Ioi 0) := by
      have h2 : IntegrableOn (fun y : ℝ ↦ y ^ (-(2 : ℝ))) (Ioi a) :=
        integrableOn_Ioi_rpow_of_lt (by norm_num) ha
      have h3 : IntegrableOn (fun y : ℝ ↦ y ^ (n - 1) • g y) (Ioi a) :=
        (integrableOn_congr_fun (fun y hy ↦ hpt y hy) measurableSet_Ioi).mpr h2
      have h4 : IntegrableOn (fun y : ℝ ↦ y ^ (n - 1) • g y) (Iic a) :=
        (integrableOn_congr_fun (fun y hy ↦ hzero y (fun h ↦ not_lt.mpr hy h))
          measurableSet_Iic).mpr integrableOn_zero
      exact (h4.union h3).mono_set fun y _ ↦ (le_or_gt y a).elim Or.inl Or.inr
    have hint : Integrable (fun x : En n ↦ g ‖x‖) volume := by
      have key := integrable_fun_norm_addHaar (volume : Measure (En n)) (f := g)
      rw [finrank_euclideanSpace_fin] at key
      exact key.mpr hIoi
    rw [h1, ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun x ↦ hg_nn _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [integral_fun_norm_addHaar volume g, finrank_euclideanSpace_fin]
    have hI : ∫ y in Ioi (0 : ℝ), y ^ (n - 1) • g y = a⁻¹ := by
      rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi (Ioi_subset_Ioi ha.le)
        (fun y hy ↦ hzero y hy.2), setIntegral_congr_fun measurableSet_Ioi (fun y hy ↦ hpt y hy),
        integral_Ioi_rpow_of_lt (by norm_num : (-(2 : ℝ)) < -1) ha,
        show (-(2 : ℝ)) + 1 = -1 by norm_num, Real.rpow_neg_one]
      ring
    rw [hI, measureReal_def]
    simp only [nsmul_eq_mul, smul_eq_mul]
    rw [div_eq_mul_inv, mul_assoc]

/-- A thin shell away from the origin carries a bounded amount of `|x|^(-n)`:
`∫ |x|^(-n) ≤ C` over `|x| > 2r` and `c - r ≤ |x| ≤ c + r`. -/
private theorem lintegral_thin_shell_rpow_le (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ c r : ℝ, 0 < r →
      ∫⁻ x in {x : En n | 2 * r < ‖x‖ ∧ c - r ≤ ‖x‖ ∧ ‖x‖ ≤ c + r},
        ENNReal.ofReal (‖x‖ ^ (-(n : ℝ)))
        ≤ ENNReal.ofReal C := by
  refine ⟨2 ^ n * (volume (ball (0 : En n) 1)).toReal, by positivity, fun c r hr ↦ ?_⟩
  by_cases hc : c ≤ r
  · have hempty : {x : En n | 2 * r < ‖x‖ ∧ c - r ≤ ‖x‖ ∧ ‖x‖ ≤ c + r} = ∅ := by grind
    rw [hempty, Measure.restrict_empty, lintegral_zero_measure]
    exact bot_le
  · push Not at hc
    have ha : 0 < max (c - r) (2 * r) := lt_max_of_lt_right (by linarith)
    have hab : max (c - r) (2 * r) ≤ c + r := max_le (by linarith) (by linarith)
    have hba : (c + r) / max (c - r) (2 * r) ≤ 2 := by
      rw [div_le_iff₀ ha]
      rcases le_total (c - r) (2 * r) with h | h
      · rw [max_eq_right h]; linarith
      · rw [max_eq_left h]; linarith
    have h1 : 0 ≤ (c + r) / max (c - r) (2 * r) := div_nonneg (by linarith) ha.le
    calc ∫⁻ x in {x : En n | 2 * r < ‖x‖ ∧ c - r ≤ ‖x‖ ∧ ‖x‖ ≤ c + r},
          ENNReal.ofReal (‖x‖ ^ (-(n : ℝ)))
        ≤ ∫⁻ x in {x : En n | max (c - r) (2 * r) ≤ ‖x‖ ∧ ‖x‖ ≤ c + r},
            ENNReal.ofReal (‖x‖ ^ (-(n : ℝ))) :=
          lintegral_mono_set fun x hx ↦ ⟨max_le hx.2.1 hx.1.le, hx.2.2⟩
      _ ≤ ENNReal.ofReal (((c + r) / max (c - r) (2 * r)) ^ n) * volume (ball (0 : En n) 1) :=
          lintegral_shell_rpow_le n ha hab
      _ ≤ ENNReal.ofReal (2 ^ n) * volume (ball (0 : En n) 1) :=
          mul_le_mul_left (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ h1 hba n)) _
      _ = ENNReal.ofReal (2 ^ n * (volume (ball (0 : En n) 1)).toReal) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal measure_ball_lt_top.ne]

/-- The shell `c - r ≤ |x| ≤ c + r` has volume at most `C c^(n-1) r` for `0 < r ≤ c`. -/
theorem volume_thin_shell_le (n : ℕ) (hn : 0 < n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ c r : ℝ, 0 < r → r ≤ c →
      volume {x : En n | c - r ≤ ‖x‖ ∧ ‖x‖ ≤ c + r} ≤ ENNReal.ofReal (C * c ^ (n - 1) * r) := by
  have : Nontrivial (En n) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; exact hn)
  refine ⟨n * 2 ^ n * (volume (ball (0 : En n) 1)).toReal, by positivity, fun c r hr hrc ↦ ?_⟩
  have hc : 0 < c := lt_of_lt_of_le hr hrc
  have hVtop : volume (ball (0 : En n) 1) ≠ ⊤ := measure_ball_lt_top.ne
  have hsub : {x : En n | c - r ≤ ‖x‖ ∧ ‖x‖ ≤ c + r} ⊆
      closedBall (0 : En n) (c + r) \ ball 0 (c - r) := by
    intro x hx
    refine ⟨mem_closedBall_zero_iff.mpr hx.2, fun h ↦ ?_⟩
    have := mem_ball_zero_iff.mp h
    linarith [hx.1]
  have hreal : (c + r) ^ n - (c - r) ^ n ≤ n * 2 ^ n * c ^ (n - 1) * r := by
    have hgeom := geom_sum₂_mul (c + r) (c - r) n
    have hsum : (Finset.range n).sum (fun i ↦ (c + r) ^ i * (c - r) ^ (n - 1 - i)) ≤
        n * (c + r) ^ (n - 1) := by
      have h := Finset.sum_le_card_nsmul (Finset.range n)
        (fun i ↦ (c + r) ^ i * (c - r) ^ (n - 1 - i)) ((c + r) ^ (n - 1)) (fun i hi ↦ ?_)
      · simpa using h
      · have hi' : i ≤ n - 1 := by grind
        calc (c + r) ^ i * (c - r) ^ (n - 1 - i) ≤ (c + r) ^ i * (c + r) ^ (n - 1 - i) := by
              gcongr; linarith
          _ = (c + r) ^ (n - 1) := by rw [← pow_add, Nat.add_sub_cancel' hi']
    have h2c : (c + r) ^ (n - 1) ≤ (2 * c) ^ (n - 1) :=
      pow_le_pow_left₀ (by linarith) (by linarith) _
    have hn1 : (2 : ℝ) ^ (n - 1) * 2 = 2 ^ n := by cas
    calc (c + r) ^ n - (c - r) ^ n
        = (Finset.range n).sum (fun i ↦ (c + r) ^ i * (c - r) ^ (n - 1 - i)) * (2 * r) := by
          linarith
      _ ≤ n * (c + r) ^ (n - 1) * (2 * r) := by gcongr
      _ ≤ n * (2 * c) ^ (n - 1) * (2 * r) := by gcongr
      _ = n * 2 ^ n * c ^ (n - 1) * r := by rw [mul_pow, ← hn1]; ring
  calc volume {x : En n | c - r ≤ ‖x‖ ∧ ‖x‖ ≤ c + r}
      ≤ volume (closedBall (0 : En n) (c + r) \ ball 0 (c - r)) := measure_mono hsub
    _ = volume (closedBall (0 : En n) (c + r)) - volume (ball (0 : En n) (c - r)) :=
        measure_sdiff (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith)))
          measurableSet_ball.nullMeasurableSet measure_ball_lt_top.ne
    _ = ENNReal.ofReal ((c + r) ^ n) * volume (ball (0 : En n) 1) -
          ENNReal.ofReal ((c - r) ^ n) * volume (ball (0 : En n) 1) := by
        rw [Measure.addHaar_ball volume (0 : En n) (show (0 : ℝ) ≤ c - r by linarith),
          Measure.addHaar_closedBall volume (0 : En n) (show (0 : ℝ) ≤ c + r by linarith),
          finrank_euclideanSpace_fin]
    _ = ENNReal.ofReal ((c + r) ^ n - (c - r) ^ n) * volume (ball (0 : En n) 1) := by
        rw [← ENNReal.sub_mul (fun _ _ ↦ hVtop), ENNReal.ofReal_sub _ (by positivity)]
    _ ≤ ENNReal.ofReal (n * 2 ^ n * c ^ (n - 1) * r) * volume (ball (0 : En n) 1) := by
        gcongr
    _ = ENNReal.ofReal (n * 2 ^ n * (volume (ball (0 : En n) 1)).toReal * c ^ (n - 1) * r) := by
        rw [← ENNReal.ofReal_toReal hVtop, ENNReal.toReal_ofReal ENNReal.toReal_nonneg,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring

/-- The truncation is the indicator of the shell times the kernel. -/
private theorem truncate_eq_indicator (K : En n → ℂ) (ε R : ℝ) :
    truncate K ε R = {z : En n | ε < ‖z‖ ∧ ‖z‖ < R}.indicator K := by
  funext z
  by_cases hz : ε < ‖z‖ ∧ ‖z‖ < R
  · simp [truncate, hz]
  · simp [truncate, hz]

/-- A truncation splits almost everywhere at an intermediate radius `m`. -/
theorem truncate_split_ae (K : En n → ℂ) {ε m R : ℝ} (hε : 0 < ε) (hm : ε ≤ m) (hR : m ≤ R) :
    truncate K ε R =ᵐ[volume] truncate K ε m + truncate K m R := by
  have key : ∀ z : En n, ‖z‖ ≠ m → truncate K ε R z = (truncate K ε m + truncate K m R) z := by
    intro z hz
    simp only [Pi.add_apply, truncate]
    rcases lt_or_gt_of_ne hz with h | h
    · have h2 : ¬ (m < ‖z‖ ∧ ‖z‖ < R) := fun hh ↦ lt_asymm h hh.1
      rw [ite_eq_right h2, add_zero]
      by_cases h1 : ε < ‖z‖
      · rw [ite_eq_left ⟨h1, h.trans_le hR⟩, ite_eq_left ⟨h1, h⟩]
      · rw [ite_eq_right (fun hh ↦ h1 hh.1), ite_eq_right (fun hh ↦ h1 hh.1)]
    · have h1 : ¬ (ε < ‖z‖ ∧ ‖z‖ < m) := fun hh ↦ lt_asymm h hh.2
      rw [ite_eq_right h1, zero_add]
      by_cases h3 : ‖z‖ < R
      · rw [ite_eq_left ⟨lt_of_le_of_lt hm h, h3⟩, ite_eq_left ⟨h, h3⟩]
      · rw [ite_eq_right (fun hh ↦ h3 hh.2), ite_eq_right (fun hh ↦ h3 hh.2)]
  have hs : volume (sphere (0 : En n) m) = 0 :=
    Measure.addHaar_sphere_of_ne_zero volume 0 (hε.trans_le hm).ne'
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hs] with z hz
  exact key z (by simpa [mem_sphere_iff_norm] using hz)

/-- The difference of two values of a truncated kernel, split into the change of the kernel inside
the shell and the change of the indicator. -/
theorem truncate_sub_truncate_eq (K : En n → ℂ) (ε R : ℝ) (x y : En n) :
    truncate K ε R (x - y) - truncate K ε R x =
      {z : En n | ε < ‖z‖ ∧ ‖z‖ < R}.indicator (fun _ ↦ (1 : ℂ)) (x - y) * (K (x - y) - K x) +
        K x * ({z : En n | ε < ‖z‖ ∧ ‖z‖ < R}.indicator (fun _ ↦ (1 : ℂ)) (x - y) -
          {z : En n | ε < ‖z‖ ∧ ‖z‖ < R}.indicator (fun _ ↦ (1 : ℂ)) x) := by
  simp only [truncate, Set.indicator, Set.mem_ofPred_eq]
  split_ifs <;> ring

/-- If the shell indicator differs at `x - y` and `x`, then `|x|` lies within `|y|` of `ε` or of
`R`. -/
theorem shell_indicator_ne {ε R : ℝ} {x y : En n}
    (h : {z : En n | ε < ‖z‖ ∧ ‖z‖ < R}.indicator (fun _ ↦ (1 : ℂ)) (x - y) ≠
      {z : En n | ε < ‖z‖ ∧ ‖z‖ < R}.indicator (fun _ ↦ (1 : ℂ)) x) :
    (ε - ‖y‖ ≤ ‖x‖ ∧ ‖x‖ ≤ ε + ‖y‖) ∨ (R - ‖y‖ ≤ ‖x‖ ∧ ‖x‖ ≤ R + ‖y‖) := by
  simp only [Set.indicator, Set.mem_ofPred_eq] at h
  have h1 := norm_sub_norm_le x y
  have h2 := norm_sub_le x y
  split_ifs at h with ha hb hb
  · exact (h rfl).elim
  · by_cases hεx : ε < ‖x‖
    · have hRx : R ≤ ‖x‖ := not_lt.mp (fun hlt ↦ hb ⟨hεx, hlt⟩)
      exact Or.inr ⟨by linarith [ha.2], by linarith [ha.2]⟩
    · exact Or.inl ⟨by linarith [ha.1], by linarith [not_lt.mp hεx]⟩
  · by_cases hεxy : ε < ‖x - y‖
    · have hRxy : R ≤ ‖x - y‖ := not_lt.mp (fun hlt ↦ ha ⟨hεxy, hlt⟩)
      exact Or.inr ⟨by linarith, by linarith [hb.2]⟩
    · exact Or.inl ⟨by linarith [hb.1], by linarith [not_lt.mp hεxy]⟩
  · exact (h rfl).elim

/-- Taking the adjoint commutes with truncation. -/
theorem kadj_truncate (K : En n → ℂ) (ε R : ℝ) :
    kadj (truncate K ε R) = truncate (kadj K) ε R := by
  funext z
  simp only [kadj, truncate, norm_neg]
  split_ifs <;> simp

/-- The adjoint of a homogeneous kernel is the homogeneous kernel of `z ↦ conj (Ω (-z))`. -/
theorem kadj_homKer (Ω : En n → ℂ) :
    kadj (homKer Ω) = homKer (fun z ↦ starRingEnd ℂ (Ω (-z))) := by
  funext z
  simp only [kadj, homKer, norm_neg, smul_neg, neg_eq_zero]
  split_ifs <;> simp [Complex.conj_ofReal]

/-- The shells are symmetric under `z ↦ -z`. -/
private theorem kadj_aux_shell_neg {a b : ℝ} (z : En n) :
    (-z) ∈ {z : En n | a < ‖z‖ ∧ ‖z‖ < b} ↔ z ∈ {z : En n | a < ‖z‖ ∧ ‖z‖ < b} := by norm_num

/-- The derivative of `z ↦ conj (Ω (-z))` on the unit sphere. -/
private theorem kadj_aux_fderiv {L : ℝ} {Ω : En n → ℂ} (h : AngularPart L Ω) (z : En n)
    (hz : ‖z‖ = 1) :
    HasFDerivAt (fun z ↦ starRingEnd ℂ (Ω (-z)))
      ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp ((fderiv ℝ Ω (-z)).comp
        (-ContinuousLinearMap.id ℝ (En n)))) z := by
  have hopen : IsOpen {z : En n | 1 / 2 < ‖z‖ ∧ ‖z‖ < 2} :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hmem : -z ∈ {z : En n | 1 / 2 < ‖z‖ ∧ ‖z‖ < 2} := by
    refine ⟨?_, ?_⟩ <;> simp [norm_neg, hz]; norm_num
  have hd : DifferentiableAt ℝ Ω (-z) :=
    (h.smooth.differentiableOn one_ne_zero).differentiableAt (hopen.mem_nhds hmem)
  have h1 : HasFDerivAt (fun z : En n ↦ -z) (-ContinuousLinearMap.id ℝ (En n)) z :=
    (hasFDerivAt_id z).neg
  have h2 := hd.hasFDerivAt.comp z h1
  have h3 := (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp z h2
  simpa [Function.comp_def] using h3

/-- `z ↦ conj (Ω (-z))` is again an angular part with the same constant. -/
theorem AngularPart.kadj {L : ℝ} {Ω : En n → ℂ} (h : AngularPart L Ω) :
    AngularPart L (fun z ↦ starRingEnd ℂ (Ω (-z))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hneg : ContDiffOn ℝ 1 (fun z : En n ↦ -z) {z : En n | 1 / 2 < ‖z‖ ∧ ‖z‖ < 2} :=
      contDiff_neg.contDiffOn
    have hmaps : MapsTo (fun z : En n ↦ -z) {z : En n | 1 / 2 < ‖z‖ ∧ ‖z‖ < 2}
        {z : En n | 1 / 2 < ‖z‖ ∧ ‖z‖ < 2} := fun z hz ↦ (kadj_aux_shell_neg z).mpr hz
    have hcomp := h.smooth.comp hneg hmaps
    have hconj := (Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp_contDiffOn hcomp
    simpa [Function.comp_def] using hconj
  · intro z hz
    have : ‖-z‖ = 1 := by rw [norm_neg, hz]
    simpa [Complex.norm_conj] using h.bound (-z) this
  · intro z hz
    have hz' : ‖-z‖ = 1 := by rw [norm_neg, hz]
    rw [(kadj_aux_fderiv h z hz).fderiv]
    calc ‖(Complex.conjCLE : ℂ →L[ℝ] ℂ).comp
          ((fderiv ℝ Ω (-z)).comp (-ContinuousLinearMap.id ℝ (En n)))‖
        ≤ ‖(Complex.conjCLE : ℂ →L[ℝ] ℂ)‖ * ‖(fderiv ℝ Ω (-z)).comp
          (-ContinuousLinearMap.id ℝ (En n))‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * (‖fderiv ℝ Ω (-z)‖ * ‖-ContinuousLinearMap.id ℝ (En n)‖) := by
          rw [Complex.conjCLE_norm]
          gcongr
          exact ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * (L * 1) := by
          gcongr
          · exact (norm_nonneg _).trans (h.dbound (-z) hz')
          · exact h.dbound (-z) hz'
          · rw [norm_neg]; exact ContinuousLinearMap.norm_id_le
      _ = L := by ring
  · set S : Set (En n) := {z : En n | 1 < ‖z‖ ∧ ‖z‖ < 2}
    have hSm : MeasurableSet S :=
      (measurableSet_lt measurable_const measurable_norm).inter
        (measurableSet_lt measurable_norm measurable_const)
    rw [← kadj_homKer]
    have hind : ∀ z : En n, S.indicator (BoussinesqBlowup.Lit.CalderonZygmund.kadj (homKer Ω)) z =
        S.indicator (fun w ↦ starRingEnd ℂ (homKer Ω w)) (-z) := by
      intro z
      by_cases hz : z ∈ S
      · have : -z ∈ S := (kadj_aux_shell_neg z).mpr hz
        rw [indicator_of_mem hz, indicator_of_mem this]; rfl
      · have : -z ∉ S := fun h' ↦ hz ((kadj_aux_shell_neg z).mp h')
        rw [indicator_of_notMem hz, indicator_of_notMem this]
    rw [← integral_indicator hSm]
    simp_rw [hind]
    rw [integral_neg_eq_self, integral_indicator hSm, integral_conj]
    have h0 : ∫ w in S, homKer Ω w = 0 := h.meanZero
    rw [h0, map_zero]

/-- A truncation away from the origin of a homogeneous kernel is integrable. -/
theorem truncate_homKer_integrable {L : ℝ} {Ω : En n → ℂ} (h : AngularPart L Ω) {ε : ℝ}
    (hε : 0 < ε) (R : ℝ) : Integrable (truncate (homKer Ω) ε R) volume := by
  refine truncate_integrable (aestronglyMeasurable_homKer h) (L * ε ^ (-(n : ℝ))) ?_
  intro z hεz _
  have hzpos : 0 < ‖z‖ := hε.trans hεz
  have hz : z ≠ 0 := norm_pos_iff.mp hzpos
  have hL : 0 ≤ L := (norm_nonneg _).trans (h.bound (‖z‖⁻¹ • z)
    (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hzpos.ne']))
  refine (norm_homKer_le h hz).trans (mul_le_mul_of_nonneg_left ?_ hL)
  exact Real.rpow_le_rpow_of_nonpos hε hεz.le (by simp)

/-- A truncation to a shell `ε < |z| < R` with `R ≤ 4ε` has `L^1` norm at most a constant that does
not depend on `ε`. -/
theorem eLpNorm_truncate_homKer_le (n : ℕ) (L : ℝ) (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Ω : En n → ℂ, AngularPart L Ω → ∀ ε R : ℝ, 0 < ε → R ≤ 4 * ε →
      eLpNorm (truncate (homKer Ω) ε R) 1 volume ≤ ENNReal.ofReal C := by
  have hvol : volume (ball (0 : En n) 1) ≠ ⊤ := measure_ball_lt_top.ne
  refine ⟨L * 4 ^ n * (volume (ball (0 : En n) 1)).toReal, by positivity, ?_⟩
  intro Ω hΩ ε R hε hR
  set S : Set (En n) := {z : En n | ε < ‖z‖ ∧ ‖z‖ < R}
  set S' : Set (En n) := {z : En n | ε ≤ ‖z‖ ∧ ‖z‖ ≤ 4 * ε}
  have hSm : MeasurableSet S :=
    (measurableSet_lt measurable_const measurable_norm).inter
      (measurableSet_lt measurable_norm measurable_const)
  have hSS' : S ⊆ S' := fun z hz ↦ ⟨hz.1.le, hz.2.le.trans hR⟩
  rw [eLpNorm_one_eq_lintegral_eNorm (truncate_homKer_integrable hΩ hε R).aestronglyMeasurable,
    truncate_eq_indicator]
  simp_rw [eNorm_indicator_eq_indicator_eNorm]
  rw [lintegral_indicator hSm]
  have hbd : ∀ z ∈ S, ‖homKer Ω z‖ₑ ≤ ENNReal.ofReal L * ENNReal.ofReal (‖z‖ ^ (-(n : ℝ))) := by
    intro z hz
    have hz0 : z ≠ 0 := by
      intro h0
      have h1 : ε < ‖z‖ := hz.1
      rw [h0, norm_zero] at h1
      exact (lt_irrefl _ (hε.trans h1)).elim
    rw [← ENNReal.ofReal_mul hL, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (norm_homKer_le hΩ hz0)
  calc ∫⁻ z in S, ‖homKer Ω z‖ₑ
      ≤ ∫⁻ z in S, ENNReal.ofReal L * ENNReal.ofReal (‖z‖ ^ (-(n : ℝ))) :=
        setLIntegral_mono' hSm hbd
    _ ≤ ∫⁻ z in S', ENNReal.ofReal L * ENNReal.ofReal (‖z‖ ^ (-(n : ℝ))) := lintegral_mono_set hSS'
    _ = ENNReal.ofReal L * ∫⁻ z in S', ENNReal.ofReal (‖z‖ ^ (-(n : ℝ))) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal L * (ENNReal.ofReal ((4 * ε / ε) ^ n) * volume (ball (0 : En n) 1)) := by
        gcongr
        exact lintegral_shell_rpow_le n hε (by linarith)
    _ = ENNReal.ofReal (L * 4 ^ n * (volume (ball (0 : En n) 1)).toReal) := by
        rw [mul_div_assoc, div_self hε.ne', mul_one, ← ENNReal.ofReal_toReal hvol,
          ENNReal.toReal_ofReal ENNReal.toReal_nonneg, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity), mul_assoc]

/-- Scaling the shell `ε < |z| < 2ε` to `1 < |w| < 2`. -/
private theorem integral_truncate_homKer_two_mul_aux_scale (Ω : En n → ℂ) {ε : ℝ}
    (hε : 0 < ε) (w : En n) :
    truncate (homKer Ω) ε (2 * ε) (ε • w) =
      (((ε ^ n)⁻¹ : ℝ) : ℂ) * truncate (homKer Ω) 1 2 w := by
  have h1 : (ε < ε * ‖w‖ ↔ 1 < ‖w‖) := by
    rw [lt_mul_iff_one_lt_right hε]
  have h2 : (ε * ‖w‖ < 2 * ε ↔ ‖w‖ < 2) := by
    rw [mul_comm 2 ε, mul_lt_mul_iff_right₀ hε]
  simp only [truncate, norm_smul, Real.norm_eq_abs, abs_of_pos hε, homKer_smul Ω hε, h1, h2]
  split_ifs <;> simp

/-- The truncation to `ε < |z| < 2ε` has integral zero. -/
private theorem integral_truncate_homKer_two_mul {L : ℝ} {Ω : En n → ℂ} (h : AngularPart L Ω)
    {ε : ℝ} (hε : 0 < ε) : ∫ z, truncate (homKer Ω) ε (2 * ε) z = 0 := by
  have hd : Module.finrank ℝ (En n) = n := by simp
  have hs := Measure.integral_comp_smul (volume : Measure (En n)) (truncate (homKer Ω) ε (2 * ε)) ε
  rw [hd] at hs
  simp_rw [integral_truncate_homKer_two_mul_aux_scale Ω hε] at hs
  rw [integral_const_mul] at hs
  have hmeas : MeasurableSet {z : En n | 1 < ‖z‖ ∧ ‖z‖ < 2} :=
    (measurableSet_lt measurable_const measurable_norm).inter
      (measurableSet_lt measurable_norm measurable_const)
  have h12 : ∫ w, truncate (homKer Ω) 1 2 w = 0 := by
    rw [truncate_eq_indicator, integral_indicator hmeas]
    exact h.meanZero
  rw [h12, mul_zero] at hs
  have hne : |(ε ^ n)⁻¹| ≠ 0 := by positivity
  exact (smul_eq_zero.mp hs.symm).resolve_left hne

/-- Scaling a shell by `t` scales the truncated kernel by `t^(-n)`. -/
private theorem integral_truncate_homKer_eq_zero_aux_scale_pt (Ω : En n → ℂ) {t : ℝ} (ht : 0 < t)
    (a b : ℝ) (w : En n) :
    truncate (homKer Ω) (t * a) (t * b) (t • w) =
      (((t ^ n)⁻¹ : ℝ) : ℂ) * truncate (homKer Ω) a b w := by
  have h1 : (t * a < t * ‖w‖ ↔ a < ‖w‖) := mul_lt_mul_iff_right₀ ht
  have h2 : (t * ‖w‖ < t * b ↔ ‖w‖ < b) := mul_lt_mul_iff_right₀ ht
  simp only [truncate, norm_smul, Real.norm_eq_abs, abs_of_pos ht, homKer_smul Ω ht, h1, h2]
  split_ifs <;> simp

/-- The integral of the truncation is invariant under scaling the shell. -/
private theorem integral_truncate_homKer_eq_zero_aux_scale (Ω : En n → ℂ) {t : ℝ} (ht : 0 < t)
    (a b : ℝ) :
    ∫ z, truncate (homKer Ω) (t * a) (t * b) z = ∫ z, truncate (homKer Ω) a b z := by
  have hd : Module.finrank ℝ (En n) = n := by simp
  have hs := Measure.integral_comp_smul (volume : Measure (En n))
    (truncate (homKer Ω) (t * a) (t * b)) t
  rw [hd] at hs
  simp_rw [integral_truncate_homKer_eq_zero_aux_scale_pt Ω ht] at hs
  rw [integral_const_mul, abs_of_pos (by positivity : (0 : ℝ) < (t ^ n)⁻¹), Complex.real_smul] at hs
  have hne : (((t ^ n)⁻¹ : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (inv_pos.mpr (pow_pos ht n)).ne'
  exact (mul_left_cancel₀ hne hs).symm

/-- The integral of a truncation splits at an intermediate radius. -/
private theorem integral_truncate_homKer_eq_zero_aux_add {L : ℝ} {Ω : En n → ℂ}
    (h : AngularPart L Ω)
    {a m b : ℝ} (ha : 0 < a) (ham : a ≤ m) (hmb : m ≤ b) :
    ∫ z, truncate (homKer Ω) a b z =
      (∫ z, truncate (homKer Ω) a m z) + ∫ z, truncate (homKer Ω) m b z := by
  rw [integral_congr_ae (truncate_split_ae (homKer Ω) ha ham hmb)]
  exact integral_add' (truncate_homKer_integrable h ha m)
    (truncate_homKer_integrable h (ha.trans_le ham) b)

/-- The integral over `1 < |z| < s t` is the sum of those over `1 < |z| < s` and `1 < |z| < t`. -/
private theorem integral_truncate_homKer_eq_zero_aux_mul {L : ℝ} {Ω : En n → ℂ}
    (h : AngularPart L Ω)
    {s t : ℝ} (hs : 1 ≤ s) (ht : 1 ≤ t) :
    ∫ z, truncate (homKer Ω) 1 (s * t) z =
      (∫ z, truncate (homKer Ω) 1 s z) + ∫ z, truncate (homKer Ω) 1 t z := by
  have hs0 : 0 < s := by linarith
  rw [integral_truncate_homKer_eq_zero_aux_add h one_pos hs
    (by nlinarith : s ≤ s * t)]
  congr 1
  have := integral_truncate_homKer_eq_zero_aux_scale Ω hs0 1 t
  rw [mul_one] at this
  exact this

/-- The integral over `1 < |z| < 2` is zero, the mean zero of the angular part. -/
private theorem integral_truncate_homKer_eq_zero_aux_two {L : ℝ} {Ω : En n → ℂ}
    (h : AngularPart L Ω) :
    ∫ z, truncate (homKer Ω) 1 2 z = 0 := by
  have := integral_truncate_homKer_two_mul h one_pos
  rw [mul_one] at this
  exact this

/-- The truncation to an empty shell has integral zero. -/
private theorem integral_truncate_homKer_eq_zero_aux_one (Ω : En n → ℂ) (a : ℝ) :
    ∫ z, truncate (homKer Ω) a a z = 0 := by
  have : truncate (homKer Ω) a a = fun _ ↦ 0 := by
    funext z
    simp only [truncate]
    split_ifs with hz
    · exact absurd (hz.1.trans hz.2) (lt_irrefl _)
    · rfl
  rw [this, integral_zero]

/-- For `s ≤ 2` the integral over `1 < |z| < s` is at most `∫ |truncate (homKer Ω) 1 2|`. -/
private theorem integral_truncate_homKer_eq_zero_aux_bound {L : ℝ} {Ω : En n → ℂ}
    (h : AngularPart L Ω)
    {s : ℝ} (hs2 : s ≤ 2) :
    ‖∫ z, truncate (homKer Ω) 1 s z‖ ≤ ∫ z, ‖truncate (homKer Ω) 1 2 z‖ := by
  refine norm_integral_le_of_norm_le (truncate_homKer_integrable h one_pos 2).norm
    (Eventually.of_forall fun z ↦ ?_)
  simp only [truncate]
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact absurd ⟨h1.1, h1.2.trans_le hs2⟩ h2
  · simp
  · simp

/-- For `1 ≤ s < 2` and every `k`, `k` times the integral over `1 < |z| < s` is the integral over
some `1 < |z| < r` with `1 ≤ r < 2`. -/
private theorem integral_truncate_homKer_eq_zero_aux_iter {L : ℝ} {Ω : En n → ℂ}
    (h : AngularPart L Ω)
    {s : ℝ} (hs1 : 1 ≤ s) (hs2 : s < 2) (k : ℕ) :
    ∃ r : ℝ, 1 ≤ r ∧ r < 2 ∧
      (k : ℂ) * ∫ z, truncate (homKer Ω) 1 s z = ∫ z, truncate (homKer Ω) 1 r z := by
  induction k with
  | zero =>
    refine ⟨1, le_rfl, by norm_num, ?_⟩
    rw [integral_truncate_homKer_eq_zero_aux_one]; simp
  | succ k ih =>
    obtain ⟨r, hr1, hr2, hk⟩ := ih
    have hmul := integral_truncate_homKer_eq_zero_aux_mul h hr1 hs1
    by_cases hrs : r * s < 2
    · refine ⟨r * s, by nlinarith, hrs, ?_⟩
      rw [hmul, ← hk]; push_cast; ring
    · push Not at hrs
      have hrs4 : r * s < 4 := by nlinarith
      refine ⟨r * s / 2, by linarith, by linarith, ?_⟩
      have h2 : ∫ z, truncate (homKer Ω) 1 (r * s) z =
          (∫ z, truncate (homKer Ω) 1 2 z) + ∫ z, truncate (homKer Ω) 1 (r * s / 2) z := by
        have := integral_truncate_homKer_eq_zero_aux_mul h (by norm_num : (1 : ℝ) ≤ 2)
          (by linarith : (1 : ℝ) ≤ r * s / 2)
        rw [show (2 : ℝ) * (r * s / 2) = r * s by ring] at this
        exact this
      rw [integral_truncate_homKer_eq_zero_aux_two h, zero_add] at h2
      rw [← h2, hmul, ← hk]; push_cast; ring

/-- The integral over `1 < |z| < s` is zero for `1 ≤ s ≤ 2`: its multiples stay bounded. -/
private theorem integral_truncate_homKer_eq_zero_aux_small {L : ℝ} {Ω : En n → ℂ}
    (h : AngularPart L Ω)
    {s : ℝ} (hs1 : 1 ≤ s) (hs2 : s ≤ 2) :
    ∫ z, truncate (homKer Ω) 1 s z = 0 := by
  rcases eq_or_lt_of_le hs2 with rfl | hs2'
  · exact integral_truncate_homKer_eq_zero_aux_two h
  set M : ℝ := ∫ z, ‖truncate (homKer Ω) 1 2 z‖
  set φ : ℂ := ∫ z, truncate (homKer Ω) 1 s z
  by_contra hne
  have hpos : 0 < ‖φ‖ := norm_pos_iff.mpr hne
  obtain ⟨k, hk⟩ := exists_nat_gt (M / ‖φ‖)
  obtain ⟨r, hr1, hr2, hkr⟩ := integral_truncate_homKer_eq_zero_aux_iter h hs1 hs2' k
  have hb : ‖(k : ℂ) * φ‖ ≤ M := by
    rw [hkr]; exact integral_truncate_homKer_eq_zero_aux_bound h hr2.le
  rw [norm_mul, Complex.norm_natCast] at hb
  rw [div_lt_iff₀ hpos] at hk
  linarith

/-- The integral over `1 < |z| < s` is zero for `1 ≤ s ≤ 2^m`. -/
private theorem integral_truncate_homKer_eq_zero_aux_pow {L : ℝ} {Ω : En n → ℂ}
    (h : AngularPart L Ω)
    (m : ℕ) : ∀ s : ℝ, 1 ≤ s → s ≤ (2 : ℝ) ^ m → ∫ z, truncate (homKer Ω) 1 s z = 0 := by
  induction m with
  | zero =>
    intro s hs1 hs2
    rw [pow_zero] at hs2
    have : s = 1 := le_antisymm hs2 hs1
    subst this
    exact integral_truncate_homKer_eq_zero_aux_one Ω 1
  | succ m ih =>
    intro s hs1 hs2
    by_cases hs : s ≤ 2
    · exact integral_truncate_homKer_eq_zero_aux_small h hs1 hs
    · push Not at hs
      have h1 : (1 : ℝ) ≤ s / 2 := by linarith
      have h2 : s / 2 ≤ (2 : ℝ) ^ m := by rw [pow_succ] at hs2; linarith
      have hmul := integral_truncate_homKer_eq_zero_aux_mul h (by norm_num : (1 : ℝ) ≤ 2) h1
      rw [show (2 : ℝ) * (s / 2) = s by ring, integral_truncate_homKer_eq_zero_aux_two h,
        ih (s / 2) h1 h2, zero_add] at hmul
      exact hmul

/-- Every truncation of a homogeneous kernel to a shell `a < |z| < b` with `a > 0` has integral
zero. -/
theorem integral_truncate_homKer_eq_zero {L : ℝ} {Ω : En n → ℂ} (h : AngularPart L Ω) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) : ∫ z, truncate (homKer Ω) a b z = 0 := by
  have hq : 1 ≤ b / a := by rw [le_div_iff₀ ha]; linarith
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (b / a) (by norm_num : (1 : ℝ) < 2)
  have hscale := integral_truncate_homKer_eq_zero_aux_scale Ω ha 1 (b / a)
  rw [mul_one, mul_div_cancel₀ b ha.ne'] at hscale
  rw [hscale]
  exact integral_truncate_homKer_eq_zero_aux_pow h m (b / a) hq hm.le

/-- Hörmander's condition for the homogeneous kernel, with a constant depending on `n` and `L`. -/
private theorem lintegral_homKer_sub_le (n : ℕ) (L : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Ω : En n → ℂ, AngularPart L Ω → ∀ y : En n, y ≠ 0 →
      ∫⁻ x in {x : En n | 2 * ‖y‖ < ‖x‖}, ‖homKer Ω (x - y) - homKer Ω x‖ₑ ≤ ENNReal.ofReal C := by
  obtain ⟨C₁, hC₁, h₁⟩ := norm_homKer_sub_le n L
  obtain ⟨C₂, hC₂, h₂⟩ := lintegral_compl_ball_rpow_le n
  refine ⟨C₁ * C₂ / 2, by positivity, fun Ω h y hy ↦ ?_⟩
  have hS : MeasurableSet {x : En n | 2 * ‖y‖ < ‖x‖} :=
    measurableSet_lt measurable_const measurable_norm
  calc ∫⁻ x in {x : En n | 2 * ‖y‖ < ‖x‖}, ‖homKer Ω (x - y) - homKer Ω x‖ₑ
      ≤ ∫⁻ x in {x : En n | 2 * ‖y‖ < ‖x‖},
          ENNReal.ofReal (C₁ * ‖y‖) * ENNReal.ofReal (‖x‖ ^ (-(n : ℝ) - 1)) := by
        refine setLIntegral_mono' hS fun x hx ↦ ?_
        rw [← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal (h₁ Ω h x y hx)
    _ = ENNReal.ofReal (C₁ * ‖y‖) *
          ∫⁻ x in {x : En n | 2 * ‖y‖ < ‖x‖}, ENNReal.ofReal (‖x‖ ^ (-(n : ℝ) - 1)) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (C₁ * ‖y‖) * ENNReal.ofReal (C₂ / (2 * ‖y‖)) := by
        gcongr
        exact h₂ (2 * ‖y‖) (by positivity)
    _ = ENNReal.ofReal (C₁ * C₂ / 2) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        field_simp

/-- The boundary term of Hörmander's condition for a truncation is bounded uniformly in `ε` and `R`.
-/
private theorem lintegral_homKer_boundary_le (n : ℕ) (L : ℝ) (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Ω : En n → ℂ, AngularPart L Ω → ∀ ε R : ℝ, 0 < ε → ∀ y : En n, y ≠ 0 →
      ∫⁻ x in {x : En n | 2 * ‖y‖ < ‖x‖},
        ‖homKer Ω x * ({z : En n | ε < ‖z‖ ∧ ‖z‖ < R}.indicator (fun _ ↦ (1 : ℂ)) (x - y) -
          {z : En n | ε < ‖z‖ ∧ ‖z‖ < R}.indicator (fun _ ↦ (1 : ℂ)) x)‖ₑ ≤ ENNReal.ofReal C := by
  classical
  obtain ⟨C₃, hC₃, h₃⟩ := lintegral_thin_shell_rpow_le n
  refine ⟨2 * (L * C₃), by positivity, fun Ω h ε R _ y hy ↦ ?_⟩
  have hr : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hT : MeasurableSet {x : En n | 2 * ‖y‖ < ‖x‖} :=
    measurableSet_lt measurable_const measurable_norm
  have hA : MeasurableSet {x : En n | 2 * ‖y‖ < ‖x‖ ∧ ε - ‖y‖ ≤ ‖x‖ ∧ ‖x‖ ≤ ε + ‖y‖} :=
    (measurableSet_lt measurable_const measurable_norm).inter
      ((measurableSet_le measurable_const measurable_norm).inter
        (measurableSet_le measurable_norm measurable_const))
  have hB : MeasurableSet {x : En n | 2 * ‖y‖ < ‖x‖ ∧ R - ‖y‖ ≤ ‖x‖ ∧ ‖x‖ ≤ R + ‖y‖} :=
    (measurableSet_lt measurable_const measurable_norm).inter
      ((measurableSet_le measurable_const measurable_norm).inter
        (measurableSet_le measurable_norm measurable_const))
  have hind : ∀ a b : En n, ‖{z : En n | ε < ‖z‖ ∧ ‖z‖ < R}.indicator (fun _ ↦ (1 : ℂ)) a -
      {z : En n | ε < ‖z‖ ∧ ‖z‖ < R}.indicator (fun _ ↦ (1 : ℂ)) b‖ ≤ 1 := by
    intro a b
    simp only [Set.indicator_apply]
    split_ifs <;> simp
  have hpt : ∀ x ∈ {x : En n | 2 * ‖y‖ < ‖x‖},
      ‖homKer Ω x * ({z : En n | ε < ‖z‖ ∧ ‖z‖ < R}.indicator (fun _ ↦ (1 : ℂ)) (x - y) -
          {z : En n | ε < ‖z‖ ∧ ‖z‖ < R}.indicator (fun _ ↦ (1 : ℂ)) x)‖ₑ ≤
        ({x : En n | 2 * ‖y‖ < ‖x‖ ∧ ε - ‖y‖ ≤ ‖x‖ ∧ ‖x‖ ≤ ε + ‖y‖} ∪
          {x : En n | 2 * ‖y‖ < ‖x‖ ∧ R - ‖y‖ ≤ ‖x‖ ∧ ‖x‖ ≤ R + ‖y‖}).indicator
          (fun x ↦ ENNReal.ofReal L * ENNReal.ofReal (‖x‖ ^ (-(n : ℝ)))) x := by
    intro x hx
    have hx' : 2 * ‖y‖ < ‖x‖ := hx
    by_cases hne : {z : En n | ε < ‖z‖ ∧ ‖z‖ < R}.indicator (fun _ ↦ (1 : ℂ)) (x - y) =
        {z : En n | ε < ‖z‖ ∧ ‖z‖ < R}.indicator (fun _ ↦ (1 : ℂ)) x
    · rw [hne, sub_self, mul_zero, eNorm_zero]
      exact bot_le
    · have hAB : x ∈ {x : En n | 2 * ‖y‖ < ‖x‖ ∧ ε - ‖y‖ ≤ ‖x‖ ∧ ‖x‖ ≤ ε + ‖y‖} ∪
          {x : En n | 2 * ‖y‖ < ‖x‖ ∧ R - ‖y‖ ≤ ‖x‖ ∧ ‖x‖ ≤ R + ‖y‖} := by
        rcases shell_indicator_ne hne with h1 | h1
        · exact Or.inl ⟨hx', h1⟩
        · exact Or.inr ⟨hx', h1⟩
      rw [Set.indicator_of_mem hAB]
      have hx0 : x ≠ 0 := by
        intro h0
        rw [h0, norm_zero] at hx'
        linarith
      rw [← ofReal_norm, norm_mul, ← ENNReal.ofReal_mul hL]
      refine ENNReal.ofReal_le_ofReal ?_
      calc ‖homKer Ω x‖ * _ ≤ (L * ‖x‖ ^ (-(n : ℝ))) * 1 :=
            mul_le_mul (norm_homKer_le h hx0) (hind _ _) (norm_nonneg _) (by positivity)
        _ = L * ‖x‖ ^ (-(n : ℝ)) := mul_one _
  calc ∫⁻ x in {x : En n | 2 * ‖y‖ < ‖x‖},
        ‖homKer Ω x * ({z : En n | ε < ‖z‖ ∧ ‖z‖ < R}.indicator (fun _ ↦ (1 : ℂ)) (x - y) -
          {z : En n | ε < ‖z‖ ∧ ‖z‖ < R}.indicator (fun _ ↦ (1 : ℂ)) x)‖ₑ
      ≤ ∫⁻ x in {x : En n | 2 * ‖y‖ < ‖x‖},
          ({x : En n | 2 * ‖y‖ < ‖x‖ ∧ ε - ‖y‖ ≤ ‖x‖ ∧ ‖x‖ ≤ ε + ‖y‖} ∪
            {x : En n | 2 * ‖y‖ < ‖x‖ ∧ R - ‖y‖ ≤ ‖x‖ ∧ ‖x‖ ≤ R + ‖y‖}).indicator
            (fun x ↦ ENNReal.ofReal L * ENNReal.ofReal (‖x‖ ^ (-(n : ℝ)))) x :=
        setLIntegral_mono' hT hpt
    _ ≤ ∫⁻ x, ({x : En n | 2 * ‖y‖ < ‖x‖ ∧ ε - ‖y‖ ≤ ‖x‖ ∧ ‖x‖ ≤ ε + ‖y‖} ∪
            {x : En n | 2 * ‖y‖ < ‖x‖ ∧ R - ‖y‖ ≤ ‖x‖ ∧ ‖x‖ ≤ R + ‖y‖}).indicator
            (fun x ↦ ENNReal.ofReal L * ENNReal.ofReal (‖x‖ ^ (-(n : ℝ)))) x :=
        setLIntegral_le_lintegral _ _
    _ = ∫⁻ x in {x : En n | 2 * ‖y‖ < ‖x‖ ∧ ε - ‖y‖ ≤ ‖x‖ ∧ ‖x‖ ≤ ε + ‖y‖} ∪
            {x : En n | 2 * ‖y‖ < ‖x‖ ∧ R - ‖y‖ ≤ ‖x‖ ∧ ‖x‖ ≤ R + ‖y‖},
          ENNReal.ofReal L * ENNReal.ofReal (‖x‖ ^ (-(n : ℝ))) :=
            lintegral_indicator (hA.union hB) _
    _ ≤ (∫⁻ x in {x : En n | 2 * ‖y‖ < ‖x‖ ∧ ε - ‖y‖ ≤ ‖x‖ ∧ ‖x‖ ≤ ε + ‖y‖},
          ENNReal.ofReal L * ENNReal.ofReal (‖x‖ ^ (-(n : ℝ)))) +
        ∫⁻ x in {x : En n | 2 * ‖y‖ < ‖x‖ ∧ R - ‖y‖ ≤ ‖x‖ ∧ ‖x‖ ≤ R + ‖y‖},
          ENNReal.ofReal L * ENNReal.ofReal (‖x‖ ^ (-(n : ℝ))) := lintegral_union_le _ _ _
    _ ≤ ENNReal.ofReal L * ENNReal.ofReal C₃ + ENNReal.ofReal L * ENNReal.ofReal C₃ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        gcongr
        · exact h₃ ε ‖y‖ hr
        · exact h₃ R ‖y‖ hr
    _ = ENNReal.ofReal (2 * (L * C₃)) := by cas

/-- Hörmander's condition holds for every truncation of a homogeneous kernel with one constant `A`,
independent of `ε` and `R`. -/
theorem truncated_hormander_uniform (n : ℕ) (L : ℝ) (hL : 0 ≤ L) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ Ω : En n → ℂ, AngularPart L Ω → ∀ ε R : ℝ, 0 < ε → ε < R →
      HormanderKernel A (truncate (homKer Ω) ε R) := by
  classical
  obtain ⟨C₁, hC₁, h₁⟩ := lintegral_homKer_sub_le n L
  obtain ⟨C₂, hC₂, h₂⟩ := lintegral_homKer_boundary_le n L hL
  refine ⟨C₁ + C₂, by positivity, fun Ω h ε R hε _ ↦ ⟨?_, ?_, fun y hy ↦ ?_⟩⟩
  · exact (truncate_homKer_integrable h hε R).aestronglyMeasurable
  · exact (truncate_homKer_integrable h hε R).locallyIntegrable
  · have hK : AEStronglyMeasurable (homKer Ω) volume := aestronglyMeasurable_homKer h
    have hf : AEMeasurable (fun x ↦ ‖homKer Ω (x - y) - homKer Ω x‖ₑ)
        (volume.restrict {x : En n | 2 * ‖y‖ < ‖x‖}) :=
      ((hK.comp_quasiMeasurePreserving
        (measurePreserving_sub_right volume y).quasiMeasurePreserving).sub hK).eNorm.restrict
    have hind : ∀ a : En n, ‖{z : En n | ε < ‖z‖ ∧ ‖z‖ < R}.indicator
        (fun _ ↦ (1 : ℂ)) a‖ₑ ≤ 1 := by
      intro a
      simp only [Set.indicator_apply]
      split_ifs <;> simp
    calc ∫⁻ x in {x : En n | 2 * ‖y‖ < ‖x‖},
          ‖truncate (homKer Ω) ε R (x - y) - truncate (homKer Ω) ε R x‖ₑ
        ≤ ∫⁻ x in {x : En n | 2 * ‖y‖ < ‖x‖}, (‖homKer Ω (x - y) - homKer Ω x‖ₑ +
            ‖homKer Ω x * ({z : En n | ε < ‖z‖ ∧ ‖z‖ < R}.indicator (fun _ ↦ (1 : ℂ)) (x - y) -
              {z : En n | ε < ‖z‖ ∧ ‖z‖ < R}.indicator (fun _ ↦ (1 : ℂ)) x)‖ₑ) := by
          refine lintegral_mono fun x ↦ ?_
          rw [truncate_sub_truncate_eq]
          refine (eNorm_add_le _ _).trans ?_
          gcongr
          rw [eNorm_mul]
          exact mul_le_of_le_one_left bot_le (hind _)
      _ = (∫⁻ x in {x : En n | 2 * ‖y‖ < ‖x‖}, ‖homKer Ω (x - y) - homKer Ω x‖ₑ) +
            ∫⁻ x in {x : En n | 2 * ‖y‖ < ‖x‖},
              ‖homKer Ω x * ({z : En n | ε < ‖z‖ ∧ ‖z‖ < R}.indicator (fun _ ↦ (1 : ℂ)) (x - y) -
                {z : En n | ε < ‖z‖ ∧ ‖z‖ < R}.indicator (fun _ ↦ (1 : ℂ)) x)‖ₑ :=
          lintegral_add_left' hf _
      _ ≤ ENNReal.ofReal C₁ + ENNReal.ofReal C₂ := add_le_add (h₁ Ω h y hy) (h₂ Ω h ε R hε y hy)
      _ = ENNReal.ofReal (C₁ + C₂) := (ENNReal.ofReal_add hC₁ hC₂).symm

/-- The dyadic shell `2^j < |z| < 2^(j+1)` of the homogeneous kernel. -/
@[expose] def shellKer (Ω : En n → ℂ) (j : ℤ) : En n → ℂ :=
  truncate (homKer Ω) ((2 : ℝ) ^ j) ((2 : ℝ) ^ (j + 1))

end BoussinesqBlowup.Lit.CalderonZygmund
