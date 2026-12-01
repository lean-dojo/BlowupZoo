/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.LocalFieldDefs2
public import NavierStokes.Unforced.CertCell.LocalModeIntegrable
public import NavierStokes.Unforced.FracCell.ModeHeightAxis
import PDE.Analysis.MeasureTheory.Integrability
import PDE.Analysis.MeasureTheory.IntervalIntegral
import PDE.Analysis.Order.MinMax

/-!
# The strip integrands of the sides of a cell are integrable for local fields

A moment on a side of a cell is an integral, over the strip up to the opposite side, of
`F/(c - o) + (s - o)/(c - o) dF`, with `F` a mode, `dF` its normal derivative and `c`, `o` the two
levels. `Breakdown.CertCell.LocalField.localSideStripIntegrable` proves that the moment integrands
are integrable for the velocity and gradient modes of a locally admissible field, except on a side
on the axis. `NavierStokes.Unforced.CertCell.LocalStrainFace` uses it.

## Motivation

A moment on a side of a cell is an integral over the strip between the side and the
opposite side of `F/(c - o) + (s - o)/(c - o) dF`, where `F` is a mode, `dF` its normal
derivative, `c` the level of the side and `o` the level of the opposite side. Every
identity for these moments needs that the integrand is integrable. The module proves this
for the velocity and gradient modes of a locally admissible field, the proposition
`LocalSideStripIntegrableStatement`. It serves the cell calculus of the cell layer
(question `unforced`).

## The idea

The strip of a side with the opposite side as the other level is the whole rectangle of
the cell. The velocity mode and the gradient modes are integrable on the rectangle. The
second derivative mode is integrable with the weight `r`, and without the weight when the
cell does not touch the axis. The coefficients `1/(c - o)` and `(s - o)/(c - o)` are
continuous. On a cell that touches the axis only the outer radial side is allowed, and
there the coefficient is `r/r₂`, which supplies the weight. On the height sides the second
integrand carries the factor `r`.

## Main results

* **all** `Breakdown.CertCell.LocalField.localSideStripIntegrable`: the proposition
  `LocalSideStripIntegrableStatement`. For a cell layout, a locally admissible field, an
  angular index `n`, a side `e` (not the side on the axis) and a component `a`: on a radial
  side the integrands built from `(velMode, G_{a0})` and from `(G_{a0}, T_{a00})` are
  integrable on the strip; on a height side those built from `(velMode, G_{a2})`, and from
  `(G_{a2}, T_{a22})` times `r`, are integrable.

The other 12 declarations are private: a continuous kernel that bounds the mode of the
second derivative, local integrability of the second derivative, products with continuous
real coefficients, and the two cases of a side.

## Relations

The module uses `NavierStokes.Unforced.CertCell.LocalModeIntegrable` and
`NavierStokes.Unforced.FracCell.ModeHeightAxis`. The statement is defined in
`NavierStokes.Unforced.CertCell.LocalFieldDefs2`. The theorem is used in
`NavierStokes.Unforced.CertCell.LocalFaceHeight` and in
`NavierStokes.Unforced.CertCell.LocalStrainFace`, where it is the hypothesis of the theorems
of `NavierStokes.Unforced.CertCell.LocalFaceSides`.

## What stays open

Nothing: the proposition is proved for every locally admissible field.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set Real

noncomputable section

namespace Breakdown.CertCell.LocalField

open SteadyCert CellCert CellCert.Assembly CellCert.CellAnalysis CellCert.CellFormula
open Breakdown.FracInternal.ModeHeightAxis Breakdown.CellCert.CellAnalysis.LowEntry.Internal

namespace Internal

private def thirdPhaseKernel (m : ℕ) (n : ℤ) (a b c : Fin 3) (θ : ℝ)
    (T : Space →L[ℝ] Space →L[ℝ] Space) : ℂ :=
  Complex.exp (-((azimuth m n * θ : ℝ) : ℂ) * Complex.I) * (frameThird θ T a b c : ℂ)

private theorem thirdPhaseKernel_continuous (m : ℕ) (n : ℤ) (a b c : Fin 3) :
    Continuous (fun q : ℝ × (Space →L[ℝ] Space →L[ℝ] Space) => thirdPhaseKernel m n a b c q.1 q.2) := by
  unfold thirdPhaseKernel frameThird frameUnit
  exact (phase_cont m n).mul (Complex.continuous_ofReal.comp
    (((continuous_snd.clm_apply ((CellCert.CellAnalysis.unit_cont c).comp continuous_fst)).clm_apply
      ((CellCert.CellAnalysis.unit_cont b).comp continuous_fst)).inner ((CellCert.CellAnalysis.unit_cont a).comp continuous_fst)))

private theorem thirdPhaseKernel_norm_le (m : ℕ) (n : ℤ) (a b c : Fin 3) (θ : ℝ)
    (T : Space →L[ℝ] Space →L[ℝ] Space) : ‖thirdPhaseKernel m n a b c θ T‖ ≤ ‖T‖ := by
  rw [thirdPhaseKernel, norm_mul, phase_norm, one_mul, Complex.norm_real, Real.norm_eq_abs]
  unfold frameThird frameUnit
  refine (CellCert.CellAnalysis.inner_unit_bound θ _ a).trans ((T.le_opNorm₂ _ _).trans ?_)
  calc ‖T‖ * ‖![radialUnit θ, angularUnit θ, axialUnit] c‖ * ‖![radialUnit θ, angularUnit θ, axialUnit] b‖
      ≤ ‖T‖ * 1 * 1 := by gcongr <;> exact CellCert.CellAnalysis.unit_norm θ _
    _ = ‖T‖ := by ring

private theorem modeThird_eq_kernel (m : ℕ) (n : ℤ) (H : Space → (Space →L[ℝ] Space →L[ℝ] Space))
    (a b c : Fin 3) (p : ℝ × ℝ) : modeThird m n H a b c p =
      (1 / (2 * π) : ℂ) * ∫ θ in Ioo (-π) π, thirdPhaseKernel m n a b c θ (H (cylPoint p.1 θ p.2)) := by
  unfold modeThird
  rw [integral_eq_integral_Ioo_of_periodic]
  · rfl
  · intro θ
    simp only [CellCert.CellAnalysis.phase_per, CellCert.CellAnalysis.cylPoint_add_two_pi, frameThird, frameUnit, radialUnit, angularUnit,
      Real.cos_add_two_pi, Real.sin_add_two_pi]

private theorem weighted_third_integrableOn {v : Space → Space} {G : Space → (Space →L[ℝ] Space)}
    {H : Space → (Space →L[ℝ] Space →L[ℝ] Space)} (hs : IsLocalSecondOrderField v G H)
    (m : ℕ) (n : ℤ) (a b c : Fin 3) (R Z : ℝ) :
    IntegrableOn (fun p : ℝ × ℝ => (p.1 : ℂ) * modeThird m n H a b c p) (Icc 0 R ×ˢ Icc (-Z) Z) := by
  have hint := (weighted_int R Z (locSecond hs) (thirdPhaseKernel m n a b c)
    (thirdPhaseKernel_continuous m n a b c) (thirdPhaseKernel_norm_le m n a b c)).const_mul
      (1 / (2 * π) : ℂ)
  refine IntegrableOn.congr_fun hint (fun p _ => ?_) (measurableSet_Icc.prod measurableSet_Icc)
  rw [modeThird_eq_kernel m n H a b c p]
  ring

end Internal

open Breakdown.CertCell.LocalField.Internal in
/-- The proposition `LocalSideStripIntegrableStatement`. For a cell layout, a locally admissible
field, an angular index `n`, a side `e` (not the side on the axis) and a component `a`: on a radial
side the integrands built from `(velMode, G_{a0})` and from `(G_{a0}, T_{a00})` are integrable on
the strip; on a height side those built from `(velMode, G_{a2})`, and from `(G_{a2}, T_{a22})` times
`r`, are integrable. Here `G_{ab}` is `L.gradModeOf n x a b` and `T_{abc}` is
`L.secondModeOf n x a b c`. -/
theorem localSideStripIntegrable : LocalSideStripIntegrableStatement := by
  intro k N c K S B L hL x hx n e a he
  have hbox := hL.box_eq
  subst hbox
  have hs := hx.1
  have hK : IsCellBox L.box := hL.box_valid
  have hsub := CellCert.CellAnalysis.rect_sub L.box hK
  have hc : IsCompact L.box.rect := CellCert.CellAnalysis.rect_compact L.box
  have hV : IntegrableOn (L.velMode n x a) L.box.rect :=
    (localModeRectIntegrable c L.box S B L hL x hx n a 0).1
  have hG0 : IntegrableOn (L.gradModeOf n x a 0) L.box.rect :=
    (localModeRectIntegrable c L.box S B L hL x hx n a 0).2
  have hG2 : IntegrableOn (L.gradModeOf n x a 2) L.box.rect :=
    (localModeRectIntegrable c L.box S B L hL x hx n a 2).2
  have hT : ∀ b c : Fin 3,
      IntegrableOn (fun p : ℝ × ℝ => (p.1 : ℂ) * L.secondModeOf n x a b c p) L.box.rect :=
    fun b c => (weighted_third_integrableOn hs L.order n a b c L.box.r₂ L.box.z₂).mono_set hsub
  have hTu : L.box.r₁ ≠ 0 → ∀ b c : Fin 3, IntegrableOn (L.secondModeOf n x a b c) L.box.rect := by
    intro h0 b c
    have hpos : 0 < L.box.r₁ := lt_of_le_of_ne hK.r_order.1 (Ne.symm h0)
    have hne : ∀ p ∈ L.box.rect, p.1 ≠ 0 := fun p hp => ne_of_gt (lt_of_lt_of_le hpos hp.1.1)
    have hco : ContinuousOn (fun p : ℝ × ℝ => ((1 / p.1 : ℝ) : ℂ)) L.box.rect :=
      Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.div continuous_fst.continuousOn hne)
    refine (IntegrableOn.continuousOn_mul hco (hT b c) hc).congr_fun (fun p hp => ?_) (CellCert.CellAnalysis.rect_meas _)
    dsimp only
    rw [← mul_assoc, ← Complex.ofReal_mul, one_div_mul_cancel (hne p hp), Complex.ofReal_one, one_mul]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hot : L.sideOther e = L.box.r₁ + L.box.r₂ - faceLevel L e := by
      rw [CellLayout.sideOther, ite_eq_left h]
    have hl : (faceLevel L e = L.box.r₁ ∧ e.val = 0) ∨ (faceLevel L e = L.box.r₂ ∧ e.val = 1) := by
      unfold faceLevel
      rcases (by omega : e.val = 0 ∨ e.val = 1) with h' | h' <;> simp [h']
    rw [hot]
    refine CellCert.CellAnalysis.radial_pair hV hG0 (faceLevel L e) _
      (Icc_min_max_add_sub_eq_Icc hK.r_order.2 (hl.imp And.left And.left)) ?_
    by_cases h0 : L.box.r₁ = 0
    · have hl2 : faceLevel L e = L.box.r₂ := by
        rcases hl with hl | hl
        · exact absurd h0 (he hl.2)
        · exact hl.1
      refine IntegrableOn.congr_fun ((hT 0 0).const_mul (((1 / L.box.r₂ : ℝ)) : ℂ)) (fun p _ => ?_)
        (CellCert.CellAnalysis.rect_meas _)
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
    exact CellCert.CellAnalysis.height_pair hV hG2 (hT 2 2) (faceLevel L e) _ (Icc_min_max_add_sub_eq_Icc hK.z_order.2 hl)

end Breakdown.CertCell.LocalField
