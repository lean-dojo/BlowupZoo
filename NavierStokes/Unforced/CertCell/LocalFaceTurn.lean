/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.LocalFieldDefs2
public import NavierStokes.Unforced.CertCell.LocalModeWeak
public import NavierStokes.Unforced.CertCell.LocalModeIntegrable
import PDE.Analysis.MeasureTheory.Integral
import PDE.Analysis.MeasureTheory.IntervalIntegral
import PDE.Analysis.MeasureTheory.Product
import PDE.Analysis.Scalar.Definitions

/-!
# The angular gradient mode on a radial face, from the velocity mode on the face

On a radial face of a cell, the entries `G_{a1}` of the gradient mode are angular derivatives of the
velocity, in the frame `1/r` times a combination of the velocity mode. The main result is
`Breakdown.CertCell.LocalField.localRadialTurn`: the radial face moment of `(G_{a1}, T_{a10})`
against a polynomial `t` equals `(1 / L.sideRadius e) * L.turnValue n x e a t`. It holds for a cell
layout and a locally admissible field, on every radial side except one on the axis.
`NavierStokes.Unforced.CertCell.LocalStrainFace` uses it, and
`NavierStokes.Unforced.CertCell.RowsMatchNormalRadial` uses `localTurnSecond` and
`localTurnRadialWeak`.

## Motivation

On a radial face `r = const` of a cell the entries `G_{a1}` of the gradient mode are angular
derivatives of the velocity. In the cylindrical frame they are `1/r` times a combination of
the velocity mode with the angular wavenumber. So their face moments should be `1/r` times
the combination `turnValue` of the side moments of the velocity mode. The module proves
this for local fields of second order, the proposition `LocalRadialTurnStatement`, with the
statements on the second derivative it needs. It serves the cell calculus of the cell
layer (question `unforced`).

## The idea

On almost every circle the frame components of the column `G e_θ` are differentiable in
the angle in the weak sense, and taking the mode gives
`r T_{010} = i k G_{00} - G_{10} - G_{01}`, `r T_{110} = i k G_{10} + G_{00} - G_{11}` and
`r T_{210} = i k G_{20} - G_{21}`. Also `T_{a10}` is the weak radial derivative of `G_{a1}`.
The main theorem combines these facts into the identity for the face moment of
`(G_{a1}, T_{a10})`: it is the turn value of the side moments of the velocity mode divided
by the radius of the side. The private lemmas supply integrability away from the axis by a
continuous kernel and the weak identity for the angular column.

## Main results

* **all** `Breakdown.CertCell.LocalField.localRadialTurn`: the proposition
  `LocalRadialTurnStatement`: for a cell layout, a locally admissible field, a radial side
  `e` (not the side on the axis) and a polynomial `t`, the radial face moment of
  `(G_{a1}, T_{a10})` against `t` equals `(1 / L.sideRadius e) * L.turnValue n x e a t`.
* **all** `Breakdown.CertCell.LocalField.localTurnSecond`: the proposition
  `LocalTurnSecondStatement`: the three formulas for `r T_{a10}` above, for almost every
  `(r, z)` with `r > 0`.
* **all** `Breakdown.CertCell.LocalField.localTurnRadialWeak`: the proposition
  `LocalTurnRadialWeakStatement`: on a valid cell box, `G_{a1}` and the line weight times
  `T_{a10}` are integrable on the rectangle, and for `ψ` of class `C¹` with
  `ψ(r₁) = ψ(r₂) = 0` and a continuous `t`, `∫_K (ψ'(r) G_{a1} + ψ(r) T_{a10}) t(z) = 0`.
* **all** `Breakdown.CertCell.LocalField.localGradModeAxis`: the proposition
  `LocalGradModeAxisStatement`: every entry of the gradient mode is integrable on
  `[0, R] × [-Z, Z]`.

The other 33 declarations are private: the splitting of a strip integrand, a continuous
kernel for the turned second derivative, integrability away from the axis, the frame in the
plane with its smoothness, and the weak identity for the angular column.

## Relations

The module uses the weak identities and the integrability of the modes from
`NavierStokes.Unforced.CertCell.LocalModeWeak` and
`NavierStokes.Unforced.CertCell.LocalModeIntegrable`. The statements are defined in
`NavierStokes.Unforced.CertCell.LocalFieldDefs2`. `localRadialTurn` is used in
`NavierStokes.Unforced.CertCell.LocalStrainFace`; `localTurnSecond` and
`localTurnRadialWeak` in `NavierStokes.Unforced.CertCell.RowsMatchNormalRadial`.

## What stays open

Nothing: the propositions are proved for every local field of second order.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff
open MeasureTheory

noncomputable section

namespace Breakdown

namespace CertCell

namespace LocalField

open SteadyCert CellCert CellCert.Assembly CellCert.CellAnalysis CellCert.CellFormula

section TurnSecond

open Set
open Breakdown.FracInternal.CornerModes LowEntry.Internal

private def turnKernel (m : ℕ) (n : ℤ) (a : Fin 3) (θ : ℝ) (M : Space →L[ℝ] Space →L[ℝ] Space) : ℂ :=
  Complex.exp (-((azimuth m n * θ : ℝ) : ℂ) * Complex.I) * (frameThird θ M a 1 0 : ℂ)

private theorem turnKernel_continuous (m : ℕ) (n : ℤ) (a : Fin 3) :
    Continuous (fun q : ℝ × (Space →L[ℝ] Space →L[ℝ] Space) => turnKernel m n a q.1 q.2) := by
  unfold turnKernel
  refine (phase_cont m n).mul (Complex.continuous_ofReal.comp ?_)
  unfold frameThird frameUnit
  exact ((continuous_snd.clm_apply ((CellCert.CellAnalysis.unit_cont 0).comp continuous_fst)).clm_apply
    ((CellCert.CellAnalysis.unit_cont 1).comp continuous_fst)).inner ((CellCert.CellAnalysis.unit_cont a).comp continuous_fst)

private theorem turnKernel_norm_le (m : ℕ) (n : ℤ) (a : Fin 3) (θ : ℝ) (M : Space →L[ℝ] Space →L[ℝ] Space) :
    ‖turnKernel m n a θ M‖ ≤ ‖M‖ := by
  rw [turnKernel, norm_mul, phase_norm, one_mul, Complex.norm_real, Real.norm_eq_abs]
  unfold frameThird
  refine (CellCert.CellAnalysis.inner_unit_bound θ _ a).trans ?_
  have h0 : ‖frameUnit θ 0‖ ≤ 1 := CellCert.CellAnalysis.unit_norm θ 0
  have h1 : ‖frameUnit θ 1‖ ≤ 1 := CellCert.CellAnalysis.unit_norm θ 1
  calc ‖M (frameUnit θ 0) (frameUnit θ 1)‖ ≤ ‖M (frameUnit θ 0)‖ * ‖frameUnit θ 1‖ := (M _).le_opNorm _
    _ ≤ (‖M‖ * ‖frameUnit θ 0‖) * 1 := mul_le_mul (M.le_opNorm _) h1 (norm_nonneg _) (by positivity)
    _ ≤ ‖M‖ := by nlinarith [norm_nonneg M, norm_nonneg (frameUnit θ 0)]

private theorem modeThird_turn_eq (m : ℕ) (n : ℤ) (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)) (a : Fin 3)
    (p : ℝ × ℝ) :
    modeThird m n H a 1 0 p = (1 / (2 * Real.pi) : ℂ) *
      ∫ θ in Ioo (-Real.pi) Real.pi, turnKernel m n a θ (H (cylPoint p.1 θ p.2)) := by
  unfold modeThird
  rw [integral_eq_integral_Ioo_of_periodic]
  · rfl
  · intro θ
    simp only [CellCert.CellAnalysis.phase_per, CellCert.CellAnalysis.cylPoint_add_two_pi, frameThird, frameUnit, radialUnit, angularUnit, Real.cos_add_two_pi,
      Real.sin_add_two_pi]

private def planeFrame (q : ℝ × ℝ) : Fin 3 → Space :=
  ![EuclideanSpace.single 0 q.1 + EuclideanSpace.single 1 q.2,
    EuclideanSpace.single 0 (-q.2) + EuclideanSpace.single 1 q.1, axialUnit]

private theorem planeFrame_circle (θ : ℝ) : planeFrame (Real.cos θ, Real.sin θ) = frameUnit θ := rfl

private theorem planeFrame_coord_smooth (a k : Fin 3) : ContDiff ℝ ∞ (fun q : ℝ × ℝ => planeFrame q a k) := by
  fin_cases a <;> fin_cases k <;>
    simp [planeFrame, axialUnit] <;>
    first | exact contDiff_const | exact contDiff_fst | exact contDiff_snd | exact contDiff_snd.neg

private theorem planeFrame_smooth (a : Fin 3) : ContDiff ℝ ∞ (fun q : ℝ × ℝ => planeFrame q a) :=
  (contDiff_piLp 2).2 fun k => planeFrame_coord_smooth a k

private def frameCoord (a : Fin 3) (q : ℝ × ℝ) : Space →L[ℝ] ℝ :=
  ∑ k : Fin 3, planeFrame q a k • EuclideanSpace.proj k

private theorem frameCoord_smooth (a : Fin 3) : ContDiff ℝ ∞ (frameCoord a) := by
  unfold frameCoord
  exact ContDiff.sum fun k _ => (planeFrame_coord_smooth a k).smul contDiff_const

private theorem frameCoord_circle (a : Fin 3) (θ : ℝ) (u : Space) :
    frameCoord a (Real.cos θ, Real.sin θ) u = inner ℝ u (frameUnit θ a) := by
  simp [frameCoord, planeFrame_circle, PiLp.inner_apply, Fin.sum_univ_three, mul_comm]

private def angularColumnCoord (a : Fin 3) (q : ℝ × ℝ) : (Space →L[ℝ] Space) →L[ℝ] ℝ :=
  (frameCoord a q).comp (ContinuousLinearMap.apply ℝ Space (planeFrame q 1))

private theorem angularColumnCoord_smooth (a : Fin 3) : ContDiff ℝ ∞ (angularColumnCoord a) :=
  (frameCoord_smooth a).clm_comp ((ContinuousLinearMap.apply ℝ Space).contDiff.comp (planeFrame_smooth 1))

private theorem angularColumnCoord_circle (a : Fin 3) (θ : ℝ) (M : Space →L[ℝ] Space) :
    angularColumnCoord a (Real.cos θ, Real.sin θ) M = inner ℝ (M (frameUnit θ 1)) (frameUnit θ a) := by
  simp only [angularColumnCoord, planeFrame_circle, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply]
  exact frameCoord_circle a θ _

/-- The mode `gradMode m n G a 1` of the angular column has the weak radial derivative
`modeThird m n H a 1 0`. For a local field of second order and a smooth `ψ` with compact support in
`r > 0`, the integral of `∂_r ψ · gradMode m n G a 1` is minus the integral of
`ψ · modeThird m n H a 1 0`. The proof writes both modes as angular means of `angularColumnCoord a`
applied to `G` and to `H` in the radial direction, and applies `cylModeWeak` to the weak gradient of
`G`. -/
private theorem angularColumn_weak (m : ℕ) (v : Space → Space) (G : Space → (Space →L[ℝ] Space))
    (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)) (hs : IsLocalSecondOrderField v G H) (n : ℤ) (a : Fin 3)
    (ψ : ℝ × ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (hpos : ∀ p ∈ tsupport ψ, 0 < p.1) :
    ∫ p, ((fderiv ℝ ψ p (1, 0) : ℝ) : ℂ) * gradMode m n G a 1 p = -∫ p, (ψ p : ℂ) * modeThird m n H a 1 0 p := by
  have hG : LocallyIntegrable G volume :=
    (SteadyCert.memLp_grad hs.measurable_gradient hs.gradient_two).locallyIntegrable (by norm_num)
  have hH : LocallyIntegrable H volume := loc_H hs.measurable_second hs.second_two
  have hHc : ∀ j, LocallyIntegrable (fun y => H y (unitVector j)) volume :=
    fun j => Breakdown.CellCert.CellFormula.loc_apply H hH _
  have hweakG : ∀ φ : Space → ℝ, IsTestScalar φ → ∀ j : Fin 3,
      ∫ y, fderiv ℝ φ y (unitVector j) • G y = -∫ y, φ y • H y (unitVector j) := by
    intro φ hφ j
    have hd : Continuous (fun y => fderiv ℝ φ y (unitVector j)) :=
      (hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const
    have i1 : Integrable (fun y => fderiv ℝ φ y (unitVector j) • G y) volume :=
      hG.integrable_smul_left_of_hasCompactSupport hd (hφ.2.fderiv_apply (𝕜 := ℝ) _)
    have i2 : Integrable (fun y => φ y • H y (unitVector j)) volume :=
      (hHc j).integrable_smul_left_of_hasCompactSupport hφ.1.continuous hφ.2
    have key : ∀ i, (∫ y, fderiv ℝ φ y (unitVector j) • G y) (unitVector i) =
        (-∫ y, φ y • H y (unitVector j)) (unitVector i) := by
      intro i
      rw [neg_apply, ContinuousLinearMap.integral_apply i1, ContinuousLinearMap.integral_apply i2]
      simpa using hs.weak_second φ hφ i j
    refine ContinuousLinearMap.ext fun u => ?_
    rw [vec_expand u]
    simp only [map_sum, map_smul, key]
  have hgm : ∀ p : ℝ × ℝ, gradMode m n G a 1 p = (1 / (2 * Real.pi) : ℂ) *
      ∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp (-(azimuth m n * θ : ℝ) * Complex.I) *
        (angularColumnCoord a (Real.cos θ, Real.sin θ) (G (cylPoint p.1 θ p.2)) : ℂ) := by
    intro p
    simp only [gradMode, modeMat, angularColumnCoord_circle]
    rfl
  have hth : ∀ p : ℝ × ℝ, modeThird m n H a 1 0 p = (1 / (2 * Real.pi) : ℂ) *
      ∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp (-(azimuth m n * θ : ℝ) * Complex.I) *
        (angularColumnCoord a (Real.cos θ, Real.sin θ) (H (cylPoint p.1 θ p.2) (radialUnit θ)) : ℂ) := by
    intro p
    simp only [modeThird, angularColumnCoord_circle]
    rfl
  simp only [hgm, hth]
  have : CompleteSpace (Space →L[ℝ] Space) := complete_of_proper
  exact integral_mul_const_mul_eq_neg _ (cylModeWeak (Space →L[ℝ] Space) G H hG hHc hweakG (angularColumnCoord a)
    (angularColumnCoord_smooth a) m n ψ hψ hc hpos).1

/-- For a local field of second order `(v, G, H)`, three formulas give `r T_{a10}` from the gradient
modes, for almost every `(r, z)` with `r > 0`. With `k = azimuth m n`,
`r T_{010} = i k G_{00} - G_{10} - G_{01}`, `r T_{110} = i k G_{10} + G_{00} - G_{11}` and
`r T_{210} = i k G_{20} - G_{21}`, where `G_{ab} = gradMode m n G a b` and
`T_{abc} = modeThird m n H a b c`. This is the proposition `LocalTurnSecondStatement`. -/
theorem localTurnSecond : LocalTurnSecondStatement := by
  intro m v G H hs n
  have hv : LocallyIntegrable v volume := hs.velocity_six.locallyIntegrable (by norm_num)
  have hG : LocallyIntegrable G volume :=
    (SteadyCert.memLp_grad hs.measurable_gradient hs.gradient_two).locallyIntegrable (by norm_num)
  have hH : LocallyIntegrable H volume := loc_H hs.measurable_second hs.second_two
  have bV : ∀ a : Fin 3, ∀ δ R : ℝ, 0 < δ →
      IntegrableOn (fun p : ℝ × ℝ => modeVec m n v p.1 p.2 a) (Icc δ R ×ˢ Icc (-R) R) :=
    fun a δ R hδ => Breakdown.CellCert.CellFormula.off_mode v hv (velKernel m n a) (velKernel_cont m n a)
      (velKernel_bound m n a) _ (fun p => modeVec_eq m n v a p) δ R hδ
  have bG : ∀ a b : Fin 3, ∀ δ R : ℝ, 0 < δ → IntegrableOn (gradMode m n G a b) (Icc δ R ×ˢ Icc (-R) R) :=
    fun a b δ R hδ => Breakdown.CellCert.CellFormula.off_mode G hG (gradKernel m n a b) (gradKernel_cont m n a b)
      (gradKernel_bound m n a b) _ (fun p => gradMode_eq m n G a b p) δ R hδ
  have bT : ∀ a : Fin 3, ∀ δ R : ℝ, 0 < δ → IntegrableOn (modeThird m n H a 1 0) (Icc δ R ×ˢ Icc (-R) R) :=
    fun a δ R hδ => Breakdown.CellCert.CellFormula.off_mode H hH (turnKernel m n a) (turnKernel_continuous m n a)
      (turnKernel_norm_le m n a) _ (fun p => modeThird_turn_eq m n H a p) δ R hδ
  have wT := angularColumn_weak m v G H hs n
  have wV : ∀ a : Fin 3, ∀ ψ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → (∀ p ∈ tsupport ψ, 0 < p.1) →
      ∫ p, ((fderiv ℝ ψ p (1, 0) : ℝ) : ℂ) * modeVec m n v p.1 p.2 a = -∫ p, (ψ p : ℂ) * gradMode m n G a 0 p :=
    fun a ψ hψ hc hpos => (localModeWeakIdentity m v G H hs n a ψ hψ hc hpos).1
  have hAn := localAngularMode m v G H hs n
  have c0 := Breakdown.CellCert.CellFormula.combine (gradMode m n G 0 1) (modeThird m n H 0 1 0) (fun p => modeVec m n v p.1 p.2 0)
    (fun p => modeVec m n v p.1 p.2 1) (gradMode m n G 0 0) (gradMode m n G 1 0)
    ((azimuth m n : ℂ) * Complex.I) (-1) (bG 0 1) (bT 0) (bV 0) (bV 1) (bG 0 0) (bG 1 0)
    (by filter_upwards [hAn] with p hp hpos; rw [(hp hpos).1]; ring) (wT 0) (wV 0) (wV 1)
  have c1 := Breakdown.CellCert.CellFormula.combine (gradMode m n G 1 1) (modeThird m n H 1 1 0) (fun p => modeVec m n v p.1 p.2 1)
    (fun p => modeVec m n v p.1 p.2 0) (gradMode m n G 1 0) (gradMode m n G 0 0)
    ((azimuth m n : ℂ) * Complex.I) 1 (bG 1 1) (bT 1) (bV 1) (bV 0) (bG 1 0) (bG 0 0)
    (by filter_upwards [hAn] with p hp hpos; rw [(hp hpos).2.1]; ring) (wT 1) (wV 1) (wV 0)
  have c2 := Breakdown.CellCert.CellFormula.combine (gradMode m n G 2 1) (modeThird m n H 2 1 0) (fun p => modeVec m n v p.1 p.2 2)
    (fun p => modeVec m n v p.1 p.2 0) (gradMode m n G 2 0) (gradMode m n G 0 0)
    ((azimuth m n : ℂ) * Complex.I) 0 (bG 2 1) (bT 2) (bV 2) (bV 0) (bG 2 0) (bG 0 0)
    (by filter_upwards [hAn] with p hp hpos; rw [(hp hpos).2.2]; ring) (wT 2) (wV 2) (wV 0)
  filter_upwards [c0, c1, c2] with p h0 h1 h2 hpos
  exact ⟨by rw [h0 hpos]; ring, by rw [h1 hpos]; ring, by rw [h2 hpos]; ring⟩

/-- For a local field of second order `(v, G, H)`, every entry `gradMode m n G a b` of the gradient
mode is integrable on `[0, R] × [-Z, Z]`. This is the proposition `LocalGradModeAxisStatement`. -/
theorem localGradModeAxis : LocalGradModeAxisStatement :=
  fun m v G H hs n a b R Z => (localModeStripIntegrable m v G H hs n R (-Z) Z).2 a b

/-- On a valid cell box `K`, `T_{a10}` is the weak radial derivative of `G_{a1}` for a local field
of second order `(v, G, H)`. Here `G_{a1} = gradMode m n G a 1` and the line weight times
`T_{a10} = modeThird m n H a 1 0` are integrable on the rectangle of `K`, and
`∫_K (ψ'(r) G_{a1} + ψ(r) T_{a10}) t(z) = 0` for `ψ` of class `C¹` with `ψ(r₁) = ψ(r₂) = 0` and a
continuous `t`. This is the proposition `LocalTurnRadialWeakStatement`. -/
theorem localTurnRadialWeak : LocalTurnRadialWeakStatement := by
  intro K hK m v G H hs n a
  have hH : LocallyIntegrable H volume := loc_H hs.measurable_second hs.second_two
  have hF : ∀ R Z : ℝ, IntegrableOn (gradMode m n G a 1) (Icc 0 R ×ˢ Icc (-Z) Z) :=
    localGradModeAxis m v G H hs n a 1
  have hg : ∀ R Z : ℝ, IntegrableOn (fun p : ℝ × ℝ => (p.1 : ℂ) * modeThird m n H a 1 0 p)
      (Icc 0 R ×ˢ Icc (-Z) Z) := by
    intro R Z
    have hw : IntegrableOn (fun p : ℝ × ℝ => (1 / (2 * Real.pi) : ℂ) *
        ((p.1 : ℂ) * ∫ θ in Ioo (-Real.pi) Real.pi, turnKernel m n a θ (H (cylPoint p.1 θ p.2))))
        (Icc 0 R ×ˢ Icc (-Z) Z) :=
      (Breakdown.FracInternal.ModeHeightAxis.weighted_int R Z hH (turnKernel m n a) (turnKernel_continuous m n a) (turnKernel_norm_le m n a)).const_mul _
    refine hw.congr_fun (fun p _ => ?_) (measurableSet_Icc.prod measurableSet_Icc)
    rw [modeThird_turn_eq]
    ring
  have hW := angularColumn_weak m v G H hs n a
  have h0 : 0 ≤ K.r₁ := hK.r_order.1
  have h12 : K.r₁ < K.r₂ := hK.r_order.2
  have hz0 : 0 ≤ K.z₁ := hK.z_order.1
  have hsub : K.rect ⊆ Icc 0 K.r₂ ×ˢ Icc (-K.z₂) K.z₂ := fun p hp =>
    ⟨⟨h0.trans hp.1.1, hp.1.2⟩, ⟨by linarith [hp.2.1, hp.2.2], hp.2.2⟩⟩
  have hFr : IntegrableOn (gradMode m n G a 1) K.rect := (hF K.r₂ K.z₂).mono_set hsub
  have hgm : AEStronglyMeasurable (modeThird m n H a 1 0) (volume.restrict K.rect) := by
    have h := ((CellCert.CellAnalysis.kmeas hH.aestronglyMeasurable (turnKernel m n a) (turnKernel_continuous m n a)).mono_measure
      ((Measure.restrict_mono hsub le_rfl).trans (restrict_Icc_prod_le_restrict_Ioi_prod K.r₂ K.z₂))).const_mul (1 / (2 * Real.pi) : ℂ)
    exact h.congr (Filter.Eventually.of_forall fun p => (modeThird_turn_eq m n H a p).symm)
  have hgr : IntegrableOn (fun p : ℝ × ℝ => (K.lineWeight p.1 : ℂ) * modeThird m n H a 1 0 p) K.rect := by
    by_cases h : K.r₁ = 0
    · refine ((hg K.r₂ K.z₂).mono_set hsub).congr_fun (fun p _ => ?_) (CellCert.CellAnalysis.rect_meas K)
      simp only [CellBox.lineWeight, h, ite_true]
    · have hδ : 0 < K.r₁ := lt_of_le_of_ne h0 (Ne.symm h)
      have hsub2 : K.rect ⊆ Icc K.r₁ (max K.r₂ K.z₂) ×ˢ Icc (-(max K.r₂ K.z₂)) (max K.r₂ K.z₂) :=
        fun p hp => ⟨⟨hp.1.1, hp.1.2.trans (le_max_left _ _)⟩,
          ⟨by linarith [hp.2.1, hp.2.2, le_max_right K.r₂ K.z₂], hp.2.2.trans (le_max_right _ _)⟩⟩
      have hI := (Breakdown.CellCert.CellFormula.off_mode H hH (turnKernel m n a) (turnKernel_continuous m n a)
        (turnKernel_norm_le m n a) _ (fun p => modeThird_turn_eq m n H a p) K.r₁ (max K.r₂ K.z₂) hδ).mono_set hsub2
      refine hI.congr_fun (fun p _ => ?_) (CellCert.CellAnalysis.rect_meas K)
      simp only [CellBox.lineWeight, h, ite_false, Complex.ofReal_one, one_mul]
  have hwpos : ∀ r, 0 < r → 0 < K.lineWeight r := by
    intro r hr
    simp only [CellBox.lineWeight]
    split_ifs <;> linarith
  have hwn : ∀ r ∈ Icc K.r₁ K.r₂, 0 ≤ K.lineWeight r := by
    intro r hr
    simp only [CellBox.lineWeight]
    split_ifs <;> linarith [hr.1]
  have hwl : ∀ r ∈ Icc K.r₁ K.r₂, r - K.r₁ ≤ (1 + (K.r₂ - K.r₁)) * K.lineWeight r := by
    intro r hr
    simp only [CellBox.lineWeight]
    split_ifs with h
    · rw [h, sub_zero]
      have : 0 ≤ r := h0.trans hr.1
      nlinarith
    · linarith [hr.2]
  refine ⟨hFr, hgr, fun ψ hψ hψ1 hψ2 t ht => ?_⟩
  exact ModeRadialWeakInternal.rect_psi hF hg hW h0 h12 (CellCert.CellAnalysis.lineWeight_cont K) hwpos hwn hwl
    hFr hgr hgm hψ hψ1 hψ2 ht

end TurnSecond

/-- For a cell layout `L` and a locally admissible field `x`, the radial face moment of
`(G_{a1}, T_{a10})` is `1/r` times a turn value of the velocity mode. For a radial side `e` that is
not on the axis and a polynomial `t`, `radialFaceMoment` of `G_{a1} = L.gradModeOf n x a 1` and
`T_{a10} = L.secondModeOf n x a 1 0` against `t` equals
`(1 / L.sideRadius e) * L.turnValue n x e a t`. This is the proposition `LocalRadialTurnStatement`.
-/
theorem localRadialTurn : LocalRadialTurnStatement := by
  intro k N c K S B L hL x hx n e a t he2 he0 ht
  have hb := hL.box_eq
  subst hb
  have hs : IsLocalSecondOrderField x.1 x.2.1 x.2.2.1 := hx.1
  have hK := hL.box_valid
  have htc : Continuous t := by
    obtain ⟨q, hq⟩ := ht
    rw [show t = fun u => q.eval u from funext hq]
    exact q.continuous
  obtain ⟨cc, oo, hco, hrad, hmom⟩ : ∃ cc oo : ℝ,
      ((cc = L.box.r₁ ∧ oo = L.box.r₂ ∧ L.box.r₁ ≠ 0) ∨ (cc = L.box.r₂ ∧ oo = L.box.r₁)) ∧
      L.sideRadius e = cc ∧ ∀ F dF : ℝ × ℝ → ℂ,
        radialFaceMoment L.box F dF (CellLayout.sideRadialIndex e) t =
          radialStripMoment cc oo L.box.z₁ L.box.z₂ F dF t := by
    rcases (show e.val = 0 ∨ e.val = 1 by omega) with h | h
    · refine ⟨L.box.r₁, L.box.r₂, Or.inl ⟨rfl, rfl, he0 h⟩, ?_, fun F dF => ?_⟩
      · simp [CellLayout.sideRadius, h]
      · simp [radialFaceMoment, CellLayout.sideRadialIndex, h]
    · refine ⟨L.box.r₂, L.box.r₁, Or.inr ⟨rfl, rfl⟩, ?_, fun F dF => ?_⟩
      · simp [CellLayout.sideRadius, h]
      · simp [radialFaceMoment, CellLayout.sideRadialIndex, h]
  have hsv : ∀ a' : Fin 3, L.sideVelocityValue n x e a' t =
      radialStripMoment cc oo L.box.z₁ L.box.z₂ (L.velMode n x a') (L.gradModeOf n x a' 0) t := by
    intro a'
    rw [CellLayout.sideVelocityValue, ite_eq_left he2, hmom]
  have hAn := localAngularMode L.order x.1 x.2.1 x.2.2.1 hs n
  have hSn := localTurnSecond L.order x.1 x.2.1 x.2.2.1 hs n
  have hWv := fun a' => localModeRadialWeak L.box hK L.order x.1 x.2.1 x.2.2.1 hs n a'
  have hTg := localTurnRadialWeak L.box hK L.order x.1 x.2.1 x.2.2.1 hs n a
  rw [hmom, hrad]
  have key := fun (V0 V1 G0 G1 : ℝ × ℝ → ℂ) (α β : ℂ) hF hdF hV0 hV1 hG0 hG1 =>
    Breakdown.CellCert.CellFormula.strip_turn L.box hK cc oo hco (L.gradModeOf n x a 1) (L.secondModeOf n x a 1 0) V0 V1 G0 G1 α β
      t htc hF hdF hV0 hV1 hG0 hG1 hTg.1 hTg.2.1 (fun ψ h1 h2 h3 => hTg.2.2 ψ h1 h2 h3 t htc)
  rcases (show a = 0 ∨ a = 1 ∨ a = 2 by fin_cases a <;> simp) with rfl | rfl | rfl
  · rw [key (L.velMode n x 0) (L.velMode n x 1) (L.gradModeOf n x 0 0) (L.gradModeOf n x 1 0)
      ((azimuth L.order n : ℂ) * Complex.I) (-1) ?_ ?_ (hWv 0).1 (hWv 1).1 (hWv 0).2.1 (hWv 1).2.1]
    · rw [CellLayout.turnValue, ite_eq_left rfl, hsv, hsv]
      ring
    · filter_upwards [hAn] with p hp hpos
      simp only [CellLayout.gradModeOf, CellLayout.velMode]
      rw [(hp hpos).1]
      ring
    · filter_upwards [hSn] with p hp hpos
      simp only [CellLayout.gradModeOf, CellLayout.secondModeOf]
      rw [(hp hpos).1]
      ring
  · rw [key (L.velMode n x 1) (L.velMode n x 0) (L.gradModeOf n x 1 0) (L.gradModeOf n x 0 0)
      ((azimuth L.order n : ℂ) * Complex.I) 1 ?_ ?_ (hWv 1).1 (hWv 0).1 (hWv 1).2.1 (hWv 0).2.1]
    · rw [CellLayout.turnValue, ite_eq_right (by decide), ite_eq_left rfl, hsv, hsv]
      ring
    · filter_upwards [hAn] with p hp hpos
      simp only [CellLayout.gradModeOf, CellLayout.velMode]
      rw [(hp hpos).2.1]
      ring
    · filter_upwards [hSn] with p hp hpos
      simp only [CellLayout.gradModeOf, CellLayout.secondModeOf]
      rw [(hp hpos).2.1]
      ring
  · rw [key (L.velMode n x 2) (L.velMode n x 0) (L.gradModeOf n x 2 0) (L.gradModeOf n x 0 0)
      ((azimuth L.order n : ℂ) * Complex.I) 0 ?_ ?_ (hWv 2).1 (hWv 0).1 (hWv 2).2.1 (hWv 0).2.1]
    · rw [CellLayout.turnValue, ite_eq_right (by decide), ite_eq_right (by decide), hsv]
      ring
    · filter_upwards [hAn] with p hp hpos
      simp only [CellLayout.gradModeOf, CellLayout.velMode]
      rw [(hp hpos).2.2]
      ring
    · filter_upwards [hSn] with p hp hpos
      simp only [CellLayout.gradModeOf, CellLayout.secondModeOf]
      rw [(hp hpos).2.2]
      ring

end LocalField

end CertCell

end Breakdown
