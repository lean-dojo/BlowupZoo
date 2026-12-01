/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.StrainFaceDefs
public import NavierStokes.Unforced.FracCell.ModeHeightAxis
import PDE.Analysis.ENNReal.Basic
import PDE.Analysis.LinearAlgebra.InnerProduct
import PDE.Analysis.MeasureTheory.Integrability
import PDE.Analysis.MeasureTheory.IntervalIntegral
import PDE.Analysis.Order.MinMax

/-!
# The strip integrands of the face moments are integrable

## Motivation

The face moments of a cell are integrals over strips of the cell. Are the integrands
integrable for every admissible field, also on a cell that touches the axis, where the
weight `r` of the natural estimates degenerates? This module proves
`SideStripIntegrableStatement`. It serves the analogue with fractional dissipation, in the
bound for one cell (question `unforced`).

## The idea

A field of second order has its velocity in `L⁶` and its gradient and second derivative in
`L²`. An angular mode at `(r, z)` is an average over the circle of radius `r`, and the
measure of space is `r dr dθ dz`, so square integrability in space gives integrability on
the half plane only with the weight `r`. For the second derivative this weight is present
in the integrand, or it can be divided out away from the axis. For the radial column
`∂_r v` of the gradient the weight is missing on a cell that touches the axis. The module
therefore proves that the two horizontal columns of the gradient, cut off to a ball, are in
`L⁶`: a cut-off column has a weak gradient in `L²`, and the Sobolev inequality in dimension
three bounds its `L⁶` norm. The modes of a function in `L⁶` are integrable up to the axis
without weight, by the bound `|w| ≤ r^(-1/5) + r |b|⁶` for `|w| ≤ |b|`.

## Main results

* **all** `Breakdown.CellCert.CellFormula.sideStripIntegrable_holds`:
  `SideStripIntegrableStatement` holds. For every admissible field in a valid cell layout,
  every mode `n`, every face `e` (not the inner face of a cell on the axis) and every
  component `a`, the strip integrands of the moments of `v_a` and of its derivative across
  the face are integrable on the cell.

The module has 28 private declarations. The main ones: the `L⁶` bound for a cut-off column
of the gradient (`col_six`), and the integrability of the modes of a function that is
dominated by a function in `L⁶` (`int_of_six`).

## Relations

The statement is defined in `NavierStokes.Unforced.FracCell.StrainFaceDefs`. The module uses
`Breakdown.CellCert.CellFormula.modeHeightAxis` and lemmas of
`NavierStokes.Unforced.FracCell.ModeHeightAxis` for the velocity modes and for the column
`∂_z v`. The `L⁶` bound for a function of compact support with a weak gradient in `L²` is
`Breakdown.SteadyCert.ModeHeightAxisInternal.six_bound_of_compact` of that module. The
theorem is used in `NavierStokes.Unforced.FracCell.StrainFaceGuarded`, in the proof of
`Breakdown.CellCert.CellFormula.strainFace_of_axis`.

## What stays open

Nothing: the statement is proved for every admissible field in a valid cell layout. The
inner face of a cell on the axis is excluded by the statement itself.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal NNReal
open MeasureTheory Filter Topology
open scoped Convolution

noncomputable section

namespace Breakdown.CellCert.CellFormula

open SteadyCert Assembly CellAnalysis
open Set Real
open Breakdown.FracInternal.ModeHeightAxis Breakdown.CellCert.CellAnalysis.LowEntry.Internal

private theorem radial_kernel_le (m : ℕ) (n : ℤ) (a : Fin 3) (θ : ℝ) (M : Space →L[ℝ] Space) :
    ‖gradKernel m n a 0 θ M‖ ≤ ‖M (unitVector 0)‖ + ‖M (unitVector 1)‖ := by
  rw [gradKernel, norm_mul, phase_norm, one_mul, Complex.norm_real, Real.norm_eq_abs]
  unfold frameMat
  refine (CellAnalysis.inner_unit_bound θ _ a).trans ?_
  have e : (![radialUnit θ, angularUnit θ, axialUnit] (0 : Fin 3)) =
      Real.cos θ • unitVector 0 + Real.sin θ • unitVector 1 := by
    show radialUnit θ = _
    simp only [radialUnit, unitVector]
    rw [euclideanSpace_single_eq_smul_single_one 0 (Real.cos θ), euclideanSpace_single_eq_smul_single_one 1 (Real.sin θ)]
  rw [e, map_add, map_smul, map_smul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_smul, Real.norm_eq_abs]
  · exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one θ)
  · exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one θ)

private theorem int_of_six {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (R Z : ℝ)
    {X : Space → E} (hXm : AEStronglyMeasurable X volume)
    (φ : ℝ → E → ℂ) (hφc : Continuous (fun q : ℝ × E => φ q.1 q.2)) {b : Space → ℝ} (hb : MemLp b 6 volume)
    (hbd : ∀ p ∈ Icc (0 : ℝ) R ×ˢ Icc (-Z) Z, ∀ θ,
      ‖φ θ (X (cylPoint p.1 θ p.2))‖ ≤ ‖b (cylPoint p.1 θ p.2)‖) :
    IntegrableOn (fun p : ℝ × ℝ => ∫ θ in Ioo (-π) π, φ θ (X (cylPoint p.1 θ p.2)))
      (Icc 0 R ×ˢ Icc (-Z) Z) := by
  have hF := CellAnalysis.kmeas hXm φ hφc
  have hS : MeasurableSet (Ioc (0 : ℝ) R ×ˢ Icc (-Z) Z) := measurableSet_Ioc.prod measurableSet_Icc
  have hSI : (Icc (0 : ℝ) R ×ˢ Icc (-Z) Z : Set (ℝ × ℝ)) =ᵐ[volume] Ioc (0 : ℝ) R ×ˢ Icc (-Z) Z :=
    Measure.set_prod_ae_eq Ioc_ae_eq_Icc.symm (EventuallyEqSet.refl _ _)
  refine IntegrableOn.congr_set_ae ?_ hSI
  have hsub : Ioc (0 : ℝ) R ×ˢ Icc (-Z) Z ⊆ Ioi (0 : ℝ) ×ˢ (univ : Set ℝ) := fun p hp => ⟨hp.1.1, trivial⟩
  set g : Space → ENNReal := fun y => ‖b y‖ₑ ^ 6 with hg_def
  have hgm : AEMeasurable g volume := hb.aestronglyMeasurable.eNorm.pow_const 6
  have hfin : ∫⁻ y, g y < ⊤ := by
    have h6 : Integrable (fun y => ‖b y‖ ^ 6) :=
      (show MemLp b ((6 : ℕ) : ENNReal) volume by exact_mod_cast hb).integrable_norm_pow (by norm_num)
    have := h6.hasFiniteIntegral
    unfold HasFiniteIntegral at this
    simpa only [eNorm_pow, eNorm_norm, hg_def] using this
  have hP : IntegrableOn (fun p : ℝ × ℝ => p.1 ^ (-(1 / 5 : ℝ))) (Ioc (0 : ℝ) R ×ˢ Icc (-Z) Z) := by
    have h1 : IntegrableOn (fun r : ℝ => r ^ (-(1 / 5 : ℝ))) (Ioc 0 R) :=
      (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := R) (by norm_num : (-1 : ℝ) < -(1 / 5))).1
    have h2 : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Icc (-Z) Z) := integrableOn_const (by simp)
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    simpa using h1.mul_prod h2
  have hpt : ∀ p ∈ Ioc (0 : ℝ) R ×ˢ Icc (-Z) Z,
      ‖∫ θ in Ioo (-π) π, φ θ (X (cylPoint p.1 θ p.2))‖ₑ ≤
        ENNReal.ofReal (2 * π) * ‖p.1 ^ (-(1 / 5 : ℝ))‖ₑ +
          ENNReal.ofReal p.1 * ∫⁻ θ in Ioo (-π) π, g (cylPoint p.1 θ p.2) := by
    intro p hp
    have hr : 0 < p.1 := hp.1.1
    have hp' : p ∈ Icc (0 : ℝ) R ×ˢ Icc (-Z) Z := ⟨⟨hr.le, hp.1.2⟩, hp.2⟩
    have hc : ‖p.1 ^ (-(1 / 5 : ℝ))‖ₑ = ENNReal.ofReal (p.1 ^ (-(1 / 5 : ℝ))) :=
      eNorm_eq_ofReal (Real.rpow_nonneg hr.le _)
    refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
    calc ∫⁻ θ in Ioo (-π) π, ‖φ θ (X (cylPoint p.1 θ p.2))‖ₑ
        ≤ ∫⁻ θ in Ioo (-π) π, (ENNReal.ofReal (p.1 ^ (-(1 / 5 : ℝ))) +
            ENNReal.ofReal p.1 * g (cylPoint p.1 θ p.2)) :=
          lintegral_mono fun θ => enorm_le_rpow_add_mul_enorm_pow p.1 hr (hbd p hp' θ)
      _ = ENNReal.ofReal (2 * π) * ‖p.1 ^ (-(1 / 5 : ℝ))‖ₑ +
          ENNReal.ofReal p.1 * ∫⁻ θ in Ioo (-π) π, g (cylPoint p.1 θ p.2) := by
          rw [lintegral_add_left measurable_const, setLIntegral_const,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, Real.volume_Ioo, hc,
            show π - -π = 2 * π by ring]
          ring
  have hA : ∫⁻ p in Ioc (0 : ℝ) R ×ˢ Icc (-Z) Z, ‖p.1 ^ (-(1 / 5 : ℝ))‖ₑ < ⊤ := hP.2
  have hB : ∫⁻ p in Ioc (0 : ℝ) R ×ˢ Icc (-Z) Z,
      ENNReal.ofReal p.1 * ∫⁻ θ in Ioo (-π) π, g (cylPoint p.1 θ p.2) < ⊤ := by
    refine lt_of_le_of_lt ?_ hfin
    rw [← half_eq g hgm]
    exact lintegral_mono' (Measure.restrict_mono hsub le_rfl) le_rfl
  refine ⟨hF.mono_measure (Measure.restrict_mono hsub le_rfl), ?_⟩
  unfold HasFiniteIntegral
  have hm1 : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (2 * π) * ‖p.1 ^ (-(1 / 5 : ℝ))‖ₑ :=
    measurable_const.mul (measurable_fst.pow_const _).eNorm
  calc ∫⁻ p in Ioc (0 : ℝ) R ×ˢ Icc (-Z) Z, ‖∫ θ in Ioo (-π) π, φ θ (X (cylPoint p.1 θ p.2))‖ₑ
      ≤ ∫⁻ p in Ioc (0 : ℝ) R ×ˢ Icc (-Z) Z, (ENNReal.ofReal (2 * π) * ‖p.1 ^ (-(1 / 5 : ℝ))‖ₑ +
          ENNReal.ofReal p.1 * ∫⁻ θ in Ioo (-π) π, g (cylPoint p.1 θ p.2)) := setLIntegral_mono' hS hpt
    _ = ENNReal.ofReal (2 * π) * (∫⁻ p in Ioc (0 : ℝ) R ×ˢ Icc (-Z) Z, ‖p.1 ^ (-(1 / 5 : ℝ))‖ₑ) +
          ∫⁻ p in Ioc (0 : ℝ) R ×ˢ Icc (-Z) Z,
            ENNReal.ofReal p.1 * ∫⁻ θ in Ioo (-π) π, g (cylPoint p.1 θ p.2) := by
        rw [lintegral_add_left hm1, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ < ⊤ := ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hA, hB⟩

private theorem ball_of_box {R Z ρ : ℝ} (hρ : ρ = 2 * |R| + |Z| + 1) {p : ℝ × ℝ}
    (hp : p ∈ Icc (0 : ℝ) R ×ˢ Icc (-Z) Z) (θ : ℝ) : ‖cylPoint p.1 θ p.2‖ ≤ ρ := by
  refine (CellAnalysis.cyl_norm _ _ _).trans ?_
  have h1 : |p.1| ≤ |R| := by rw [abs_of_nonneg hp.1.1]; exact hp.1.2.trans (le_abs_self R)
  have h2 : |p.2| ≤ |Z| :=
    abs_le.2 ⟨by linarith [hp.2.1, le_abs_self Z, neg_abs_le Z], hp.2.2.trans (le_abs_self Z)⟩
  rw [hρ]
  linarith

private theorem radial_col_int {m : ℕ} {v : Space → Space} {G : Space → (Space →L[ℝ] Space)}
    {H : Space → (Space →L[ℝ] Space →L[ℝ] Space)} (hs : IsSecondOrderField m v G H)
    (m' : ℕ) (n : ℤ) (a : Fin 3) (R Z : ℝ) :
    IntegrableOn (gradMode m' n G a 0) (Icc 0 R ×ˢ Icc (-Z) Z) := by
  set ρ : ℝ := 2 * |R| + |Z| + 1 with hρ
  have hρ0 : 0 < ρ := by positivity
  have hχ : IsTestScalar (radialCutoff ρ) := ⟨contDiff_radialCutoff hρ0, hasCompactSupport_radialCutoff hρ0⟩
  have hχ1 : ∀ y, |radialCutoff ρ y| ≤ 1 := fun y => by
    rw [abs_of_nonneg (radialCutoff_nonneg ρ y)]
    exact radialCutoff_le_one ρ y
  have hb : MemLp (fun y => ‖radialCutoff ρ y • G y (unitVector 0)‖ +
      ‖radialCutoff ρ y • G y (unitVector 1)‖) 6 volume :=
    (SteadyCert.col_six hs hχ hχ1 0).norm.add (SteadyCert.col_six hs hχ hχ1 1).norm
  have hint := (int_of_six R Z hs.measurable_gradient (gradKernel m' n a 0) (gradKernel_cont m' n a 0) hb
    (fun p hp θ => by
      rw [radialCutoff_eq_one hρ0 (ball_of_box hρ hp θ), one_smul, one_smul,
        Real.norm_of_nonneg (by positivity)]
      exact radial_kernel_le m' n a θ _)).const_mul (1 / (2 * π) : ℂ)
  refine IntegrableOn.congr_fun hint (fun p _ => ?_) (measurableSet_Icc.prod measurableSet_Icc)
  rw [gradMode_eq m' n G a 0 p]

private theorem vel_col_int {m : ℕ} {v : Space → Space} {G : Space → (Space →L[ℝ] Space)}
    {H : Space → (Space →L[ℝ] Space →L[ℝ] Space)} (hs : IsSecondOrderField m v G H)
    (m' : ℕ) (n : ℤ) (a : Fin 3) (R Z : ℝ) :
    IntegrableOn (fun p : ℝ × ℝ => modeVec m' n v p.1 p.2 a) (Icc 0 R ×ˢ Icc (-Z) Z) := by
  have hint := (Breakdown.FracInternal.ModeHeightAxis.vel_int R Z hs.velocity_six (velKernel m' n a)
    (velKernel_cont m' n a) (velKernel_bound m' n a)).const_mul (1 / (2 * π) : ℂ)
  refine IntegrableOn.congr_fun hint (fun p _ => ?_) (measurableSet_Icc.prod measurableSet_Icc)
  rw [modeVec_eq m' n v a p]

private def thirdKer (m : ℕ) (n : ℤ) (a b c : Fin 3) (θ : ℝ) (T : Space →L[ℝ] Space →L[ℝ] Space) : ℂ :=
  Complex.exp (-((azimuth m n * θ : ℝ) : ℂ) * Complex.I) * (frameThird θ T a b c : ℂ)

private theorem thirdKer_cont (m : ℕ) (n : ℤ) (a b c : Fin 3) :
    Continuous (fun q : ℝ × (Space →L[ℝ] Space →L[ℝ] Space) => thirdKer m n a b c q.1 q.2) := by
  unfold thirdKer frameThird frameUnit
  exact (phase_cont m n).mul (Complex.continuous_ofReal.comp
    (((continuous_snd.clm_apply ((CellAnalysis.unit_cont c).comp continuous_fst)).clm_apply
      ((CellAnalysis.unit_cont b).comp continuous_fst)).inner ((CellAnalysis.unit_cont a).comp continuous_fst)))

private theorem thirdKer_bound (m : ℕ) (n : ℤ) (a b c : Fin 3) (θ : ℝ) (T : Space →L[ℝ] Space →L[ℝ] Space) :
    ‖thirdKer m n a b c θ T‖ ≤ ‖T‖ := by
  rw [thirdKer, norm_mul, phase_norm, one_mul, Complex.norm_real, Real.norm_eq_abs]
  unfold frameThird frameUnit
  refine (CellAnalysis.inner_unit_bound θ _ a).trans ((T.le_opNorm₂ _ _).trans ?_)
  calc ‖T‖ * ‖![radialUnit θ, angularUnit θ, axialUnit] c‖ * ‖![radialUnit θ, angularUnit θ, axialUnit] b‖
      ≤ ‖T‖ * 1 * 1 := by gcongr <;> exact CellAnalysis.unit_norm θ _
    _ = ‖T‖ := by ring

private theorem third_eq (m : ℕ) (n : ℤ) (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)) (a b c : Fin 3)
    (p : ℝ × ℝ) : modeThird m n H a b c p =
      (1 / (2 * π) : ℂ) * ∫ θ in Ioo (-π) π, thirdKer m n a b c θ (H (cylPoint p.1 θ p.2)) := by
  unfold modeThird
  rw [integral_eq_integral_Ioo_of_periodic]
  · rfl
  · intro θ
    simp only [CellAnalysis.phase_per, CellAnalysis.cylPoint_add_two_pi, frameThird, frameUnit, radialUnit, angularUnit,
      Real.cos_add_two_pi, Real.sin_add_two_pi]

private theorem third_weighted {m : ℕ} {v : Space → Space} {G : Space → (Space →L[ℝ] Space)}
    {H : Space → (Space →L[ℝ] Space →L[ℝ] Space)} (hs : IsSecondOrderField m v G H)
    (m' : ℕ) (n : ℤ) (a b c : Fin 3) (R Z : ℝ) :
    IntegrableOn (fun p : ℝ × ℝ => (p.1 : ℂ) * modeThird m' n H a b c p) (Icc 0 R ×ˢ Icc (-Z) Z) := by
  have hint := (weighted_int R Z (SteadyCert.second_loc hs) (thirdKer m' n a b c) (thirdKer_cont m' n a b c)
    (thirdKer_bound m' n a b c)).const_mul (1 / (2 * π) : ℂ)
  refine IntegrableOn.congr_fun hint (fun p _ => ?_) (measurableSet_Icc.prod measurableSet_Icc)
  rw [third_eq m' n H a b c p]
  ring

theorem sideStripIntegrable_holds : SideStripIntegrableStatement := by
  intro k N c K S B L hL x hx n e a he
  have hs : IsSecondOrderField L.order x.1 x.2.1 x.2.2.1 := by rw [hL.order_eq]; exact hx.1
  have hK : IsCellBox L.box := hL.box_eq ▸ hL.box_valid
  have he' : e.val = 0 → L.box.r₁ ≠ 0 := by rw [hL.box_eq]; exact he
  clear he
  have hsub := CellAnalysis.rect_sub L.box hK
  have hc : IsCompact L.box.rect := CellAnalysis.rect_compact L.box
  have hV : IntegrableOn (L.velMode n x a) L.box.rect :=
    (vel_col_int hs L.order n a L.box.r₂ L.box.z₂).mono_set hsub
  have hG0 : IntegrableOn (L.gradModeOf n x a 0) L.box.rect :=
    (radial_col_int hs L.order n a L.box.r₂ L.box.z₂).mono_set hsub
  have hG2 : IntegrableOn (L.gradModeOf n x a 2) L.box.rect :=
    (modeHeightAxis L.order x.1 x.2.1 x.2.2.1 hs n a L.box.r₂ L.box.z₂).mono_set hsub
  have hT : ∀ b c : Fin 3, IntegrableOn (fun p : ℝ × ℝ => (p.1 : ℂ) * L.secondModeOf n x a b c p) L.box.rect :=
    fun b c => (third_weighted hs L.order n a b c L.box.r₂ L.box.z₂).mono_set hsub
  have hTu : L.box.r₁ ≠ 0 → ∀ b c : Fin 3, IntegrableOn (L.secondModeOf n x a b c) L.box.rect := by
    intro h0 b c
    have hpos : 0 < L.box.r₁ := lt_of_le_of_ne hK.r_order.1 (Ne.symm h0)
    have hne : ∀ p ∈ L.box.rect, p.1 ≠ 0 := fun p hp => ne_of_gt (lt_of_lt_of_le hpos hp.1.1)
    have hco : ContinuousOn (fun p : ℝ × ℝ => ((1 / p.1 : ℝ) : ℂ)) L.box.rect :=
      Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.div continuous_fst.continuousOn hne)
    refine (IntegrableOn.continuousOn_mul hco (hT b c) hc).congr_fun (fun p hp => ?_) (CellAnalysis.rect_meas _)
    dsimp only
    rw [← mul_assoc, ← Complex.ofReal_mul, one_div_mul_cancel (hne p hp), Complex.ofReal_one, one_mul]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hot : L.sideOther e = L.box.r₁ + L.box.r₂ - faceLevel L e := by
      rw [CellLayout.sideOther, ite_eq_left h]
    have hl : (faceLevel L e = L.box.r₁ ∧ e.val = 0) ∨ (faceLevel L e = L.box.r₂ ∧ e.val = 1) := by
      unfold faceLevel
      rcases (by omega : e.val = 0 ∨ e.val = 1) with h' | h' <;> simp [h']
    rw [hot]
    refine CellAnalysis.radial_pair hV hG0 (faceLevel L e) _ (Icc_min_max_add_sub_eq_Icc hK.r_order.2 (hl.imp And.left And.left)) ?_
    by_cases h0 : L.box.r₁ = 0
    · have hl2 : faceLevel L e = L.box.r₂ := by
        rcases hl with hl | hl
        · exact absurd h0 (he' hl.2)
        · exact hl.1
      refine IntegrableOn.congr_fun ((hT 0 0).const_mul (((1 / L.box.r₂ : ℝ)) : ℂ)) (fun p _ => ?_) (CellAnalysis.rect_meas _)
      rw [hl2, h0]
      simp only [zero_add, sub_self, sub_zero]
      push_cast
      ring
    · exact integrableOn_ofReal_mul_of_continuous hc (by fun_prop) (hTu h0 0 0)
  · have h2 : ¬ e.val < 2 := by omega
    have hot : L.sideOther e = L.box.z₁ + L.box.z₂ - faceLevel L e := by
      rw [CellLayout.sideOther, ite_eq_right h2]
    have hl : faceLevel L e = L.box.z₁ ∨ faceLevel L e = L.box.z₂ := by
      unfold faceLevel
      rcases (by omega : e.val = 2 ∨ e.val = 3) with h' | h' <;> simp [h']
    rw [hot]
    exact CellAnalysis.height_pair hV hG2 (hT 2 2) (faceLevel L e) _ (Icc_min_max_add_sub_eq_Icc hK.z_order.2 hl)

end Breakdown.CellCert.CellFormula
