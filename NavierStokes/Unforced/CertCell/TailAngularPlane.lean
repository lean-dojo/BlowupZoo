/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.TailAngular
public import NavierStokes.Unforced.CertCell.ModeRotationNorms
public import NavierStokes.Unforced.FracCell.CylIntegral
import PDE.Analysis.MeasureTheory.AlmostEverywhere
import PDE.Analysis.MeasureTheory.Measurability

/-!
# The angular relations on the half plane, and the cylindrical change of variables

The angular relations between the five norms of a mode hold at almost every time and point of space,
and we transfer them to almost every point of the half plane.
`Breakdown.CertCell.TailBand.angularModeBounds` states the result: for every perturbation with
period `P > 0`, `AngularRelations |labelAzimuth mm ι| r` holds for the norms of the mode of `ι` at
almost every `(r, z)`. `NavierStokes.Unforced.CertCell.AssemblyOffModes` and
`NavierStokes.Unforced.CertCell.TailExteriorLinks` use it, and many modules use the lemmas on the
map `(p, φ) ↦ axialRot φ (planePoint p)`.

## Motivation

The tests of the tail part are made at points `(r, z)` of the meridian half plane, for the
modes `labelVel`, `labelGrad` and `labelHess`, which are taken at time zero and angle zero.
The azimuthal gain is known for almost every time and point of space. This module transfers
it to almost every point of the half plane. It also collects the measure theory of the map
`(p, φ) ↦ axialRot φ (planePoint p)`. It serves the tail part and the assembly of the cell
layer (question `unforced`).

## The idea

A mode at a rotated point, or at a shifted time, is the mode at the original point times a
phase of modulus one and a rotation of its components. So the five norms in `AngularRelations`
depend only on `(r, z)`. In cylindrical coordinates,
`∫ F = ∫ r ∫ F(axialRot θ (planePoint (r, z))) dθ dr dz` over `r > 0`, `z ∈ ℝ` and
`θ ∈ (-π, π)`. Hence a property that holds at almost every point of space holds, for almost
every `p` of the half plane, at some rotated point `axialRot θ (planePoint p)`. Choosing a
time at which the pointwise relations hold for almost every point, and then such an angle,
gives the relations at almost every `p`. The same change of variables shows that the map
`(p, τ, φ) ↦ (τ, axialRot φ (planePoint p))` pulls null sets back to null sets, and that
averages over the time and the angle are measurable functions of `p`.

## Main results

* **all** `Breakdown.CertCell.TailBand.angularModeBounds`: the proposition
  `AngularModeBounds`. For every perturbation `(v, G, H, g)` with period `P > 0`, every azimuth
  order `mm` and label `ι`, for almost every `p = (r, z)` of the half plane,
  `AngularRelations |labelAzimuth mm ι| r` holds for the norms of `labelHess mm ι H p`, of its
  curl gradient, of `labelGrad mm ι G p`, of its curl and of `labelVel mm ι v p`.
* **all** `Breakdown.CertCell.TailBand.angularModeBounds_of`: the same from
  `AngularModePointwise`.
* **general lemma** `Breakdown.CertCell.TailBand.lintegral_eq_cylindrical`: for a measurable
  `F : Space → [0, ∞]`, `∫ F` equals the integral over `r > 0`, `z ∈ ℝ` of `r` times the
  integral over `θ ∈ (-π, π)` of `F (axialRot θ (planePoint (r, z)))`.
* **general lemma** `Breakdown.CertCell.TailBand.ae_exists_rotation_planePoint_of_ae`: if `Q` holds
  at almost every point of space, then for almost every `p` of the half plane there is an angle `θ`
  with `Q (axialRot θ (planePoint p))`.
* **general lemma** `Breakdown.CertCell.TailBand.ae_volume_rotation_planePoint_eq_zero`: for a
  measurable null set `N` of space and almost every `p` of the half plane, the set of angles
  `φ` with `axialRot φ (planePoint p) ∈ N` is a null set.
* **general lemma** `Breakdown.CertCell.TailBand.quasiMeasurePreserving_orbitPlane`: the map
  `(p, τ, φ) ↦ (τ, axialRot φ (planePoint p))` from the half plane times `ℝ × ℝ` to
  `ℝ × Space` is quasi measure preserving.
* **all** `Breakdown.CertCell.TailBand.aestronglyMeasurable_labelFields`: for a perturbation,
  `labelVel mm ι v`, `labelGrad mm ι G` and `labelHess mm ι H` are almost everywhere strongly
  measurable on the half plane.
* **general lemma**
  `Breakdown.CertCell.TailBand.Internal.AngularPlane.aestronglyMeasurable_orbitAverage`: for an
  almost everywhere strongly measurable `u` on `ℝ × Space` and a continuous `Φ`, the average over
  `τ ∈ [0, 1]` and `φ ∈ [0, 2π]` of the phase of a harmonic times
  `Φ φ (u (τ, axialRot φ (planePoint p)))` is an almost everywhere strongly measurable function of
  `p` on the half plane.

Eight further lemmas are small facts: `planePoint_eq`, `axialRot_planePoint`,
`continuous_orbitPlane`, `cylRadius_planePoint`, `axialRot_add_int_mul`,
`volume_eq_zero_of_periodic`, `quasiMeasurePreserving_of_eq` and `aestronglyMeasurable_of_coord`.

## Relations

The module imports `NavierStokes.Unforced.CertCell.TailAngular` for
`Breakdown.CertCell.TailBand.angularModePointwise`,
`NavierStokes.Unforced.CertCell.ModeRotationNorms` for the invariance of the norms of a mode
under phases and rotations, and `NavierStokes.Unforced.FracCell.CylIntegral` for the
cylindrical coordinates. `Breakdown.CertCell.TailBand.AngularModeBounds` is defined in
`NavierStokes.Unforced.CertCell.TailStatements`. The module is imported by 14 modules.
`angularModeBounds` is used by `NavierStokes.Unforced.CertCell.AssemblyOffModes` and
`NavierStokes.Unforced.CertCell.TailExteriorLinks`; `aestronglyMeasurable_labelFields` by nine
other modules; `lintegral_eq_cylindrical` by five, among them
`NavierStokes.Unforced.CertCell.FormNegativeFinite` and
`NavierStokes.Unforced.CertCell.MeanStretchOrbit`; `quasiMeasurePreserving_orbitPlane` by
`NavierStokes.Unforced.CertCell.AssemblyTrueRegularParts`,
`NavierStokes.Unforced.CertCell.FormNegativeSquareSum` and
`NavierStokes.Unforced.CertCell.MeanStretchOrbit`.

## What stays open

Nothing: the statements are proved for every perturbation, and the lemmas of measure theory
in full generality as stated.
-/

open PDE.Analysis

@[expose] public section

open scoped ENNReal
open MeasureTheory Filter

noncomputable section

namespace Breakdown

namespace CertCell

namespace TailBand

namespace Internal.AngularPlane

open CellCert.Spectral.Internal.CylIntegral

theorem planePoint_eq (p : ℝ × ℝ) : planePoint p = p.1 • unitVector 0 + p.2 • unitVector 2 := by
  ext i
  fin_cases i <;> simp [planePoint, CellCert.CellAnalysis.cylPoint, unitVector]

theorem continuous_planePoint : Continuous planePoint := by
  have e : planePoint = fun p : ℝ × ℝ => p.1 • unitVector 0 + p.2 • unitVector 2 := funext planePoint_eq
  rw [e]
  fun_prop

theorem axialRot_planePoint (θ : ℝ) (p : ℝ × ℝ) :
    axialRot θ (planePoint p) = CellCert.Spectral.cylPoint p.1 θ p.2 := by
  ext i
  fin_cases i <;> simp [axialRot, planePoint, CellCert.CellAnalysis.cylPoint, CellCert.Spectral.cylPoint,
    unitVector] <;> ring

theorem continuous_orbitPlane : Continuous (fun x : (ℝ × ℝ) × ℝ => axialRot x.2 (planePoint x.1)) := by
  have e : (fun x : (ℝ × ℝ) × ℝ => axialRot x.2 (planePoint x.1)) =
      fun x => axialRot x.2 (x.1.1 • unitVector 0 + x.1.2 • unitVector 2) := by
    funext x
    rw [planePoint_eq]
  rw [e]
  unfold axialRot
  fun_prop

end Internal.AngularPlane

open Internal.AngularPlane CellCert.Spectral.Internal.CylIntegral in
/-- Integration in cylindrical coordinates for a measurable `F : Space → [0, ∞]`. The integral `∫ F`
equals the integral over `r > 0`, `z ∈ ℝ` of `r` times the integral over `θ ∈ (-π, π)` of
`F (axialRot θ (planePoint (r, z)))`. -/
theorem lintegral_eq_cylindrical (F : Space → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ y, F y = ∫⁻ p in Set.Ioi (0 : ℝ) ×ˢ Set.univ, ENNReal.ofReal p.1 *
      ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi, F (axialRot θ (planePoint p)) := by
  set g : (ℝ × ℝ) × ℝ → ℝ≥0∞ := fun w => F (toSpace w) with hg
  set Hf : (ℝ × ℝ) × ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal x.1.1 * g (cylMap.symm x) with hHf
  have hsw : (fun x => Hf (swapEquiv x)) =
      fun x : (ℝ × ℝ) × ℝ => ENNReal.ofReal x.1.1 * F (axialRot x.2 (planePoint x.1)) := by
    funext x
    obtain ⟨⟨r, z⟩, θ⟩ := x
    simp only [hHf, hg, swapEquiv_apply, axialRot_planePoint]
    rw [← toSpace_apply]
    rfl
  have hmeas : Measurable (fun x : (ℝ × ℝ) × ℝ => ENNReal.ofReal x.1.1 * F (axialRot x.2 (planePoint x.1))) :=
    (ENNReal.measurable_ofReal.comp (measurable_fst.comp measurable_fst)).mul
      (hF.comp continuous_orbitPlane.measurable)
  calc ∫⁻ y, F y = ∫⁻ w, g w := (toSpace_mp.lintegral_comp_emb toSpace.measurableEmbedding F).symm
    _ = ∫⁻ w in cylMap.symm '' cylMap.target, g w := by
        rw [setLIntegral_congr image_ae, Measure.restrict_univ]
    _ = ∫⁻ x in cylMap.target, ENNReal.ofReal |(cylDeriv x).det| * g (cylMap.symm x) :=
        lintegral_image_eq_lintegral_abs_det_fderiv_mul volume cylMap.open_target.measurableSet
          (fun x _ => (hasDeriv x).hasFDerivWithinAt) cylMap.symm.injOn g
    _ = ∫⁻ x in cylMap.target, Hf x := by
        refine setLIntegral_congr_fun cylMap.open_target.measurableSet fun x hx => ?_
        rw [abs_det_eq hx]
    _ = ∫⁻ x in swapEquiv ⁻¹' cylMap.target, Hf (swapEquiv x) :=
        (swapEquiv_mp.setLIntegral_comp_preimage_emb swapEquiv.measurableEmbedding Hf _).symm
    _ = ∫⁻ x in (Set.Ioi (0 : ℝ) ×ˢ Set.univ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
          ENNReal.ofReal x.1.1 * F (axialRot x.2 (planePoint x.1)) := by
        rw [swapEquiv_preimage, hsw]
    _ = _ := by
        rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ hmeas.aemeasurable]
        refine lintegral_congr fun p => ?_
        show ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi, ENNReal.ofReal p.1 * F (axialRot θ (planePoint p)) = _
        exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-- If `Q` holds at almost every point of space, then for almost every `p` of the half plane there
is an angle `θ` with `Q (axialRot θ (planePoint p))`. -/
theorem ae_exists_rotation_planePoint_of_ae {Q : Space → Prop} (hQ : ∀ᵐ y, Q y) :
    ∀ᵐ p ∂(volume.restrict halfPlane), ∃ θ : ℝ, Q (axialRot θ (planePoint p)) := by
  set N := toMeasurable volume {y | ¬ Q y} with hNdef
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN0 : volume N = 0 := by
    rw [hNdef, measure_toMeasurable]
    exact ae_iff.1 hQ
  have hsub : {y | ¬ Q y} ⊆ N := subset_toMeasurable _ _
  have hmθ : Measurable (fun x : (ℝ × ℝ) × ℝ => N.indicator (1 : Space → ℝ≥0∞) (axialRot x.2 (planePoint x.1))) :=
    (measurable_one.indicator hNm).comp Internal.AngularPlane.continuous_orbitPlane.measurable
  have hmI : Measurable (fun p : ℝ × ℝ => ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi,
      N.indicator (1 : Space → ℝ≥0∞) (axialRot θ (planePoint p))) := hmθ.lintegral_prod_right'
  have h0 := lintegral_eq_cylindrical (N.indicator 1) (measurable_one.indicator hNm)
  rw [lintegral_indicator_one hNm, hN0] at h0
  have hae := (lintegral_eq_zero_iff ((ENNReal.measurable_ofReal.comp measurable_fst).mul hmI)).1 h0.symm
  have hS : ∀ᵐ p ∂(volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ)), ∃ θ : ℝ, Q (axialRot θ (planePoint p)) := by
    filter_upwards [hae, ae_restrict_mem (measurableSet_Ioi.prod MeasurableSet.univ)] with p hp hpS
    have hp1 : 0 < p.1 := hpS.1
    have hI : ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi, N.indicator (1 : Space → ℝ≥0∞) (axialRot θ (planePoint p)) = 0 := by
      have hp' := hp
      simp only [Pi.mul_apply, Pi.zero_apply, mul_eq_zero] at hp'
      rcases hp' with h | h
      · simp only [Function.comp_apply, ENNReal.ofReal_eq_zero] at h
        linarith
      · exact h
    have hθ := (lintegral_eq_zero_iff (hmθ.comp (measurable_const.prodMk measurable_id))).1 hI
    have hne : volume.restrict (Set.Ioo (-Real.pi) Real.pi) ≠ 0 := by
      rw [Ne, Measure.restrict_eq_zero, Real.volume_Ioo, ENNReal.ofReal_eq_zero, not_le]
      linarith [Real.pi_pos]
    have : (ae (volume.restrict (Set.Ioo (-Real.pi) Real.pi))).NeBot := ae_neBot.2 hne
    obtain ⟨θ, hθ⟩ := hθ.exists
    refine ⟨θ, ?_⟩
    by_contra hq
    have hmem : axialRot θ (planePoint p) ∈ N := hsub hq
    simp [Set.indicator_of_mem hmem] at hθ
  exact ae_restrict_of_ae_restrict_of_subset (Set.prod_mono le_rfl (Set.subset_univ _)) hS

namespace Internal.AngularPlane

theorem cylRadius_planePoint {p : ℝ × ℝ} (hp : 0 < p.1) : cylRadius (planePoint p) = p.1 := by
  unfold cylRadius
  rw [planePoint_eq]
  simp [unitVector, Real.sqrt_sq hp.le]

end Internal.AngularPlane

open Internal.AngularPlane Coercive.Internal.ModeRotation Coercive.FrequencySeminorm.Internal in
/-- `AngularModePointwise` implies `AngularModeBounds`: the relations `AngularRelations` between the
norms of the modes pass from space-time to the half plane. The conclusion says that for a
perturbation with `0 < P` and all `mm`, `ι`, at almost every `p` of the half plane
`AngularRelations` holds for `|labelAzimuth mm ι|`, `p.1` and the norms of `labelHess mm ι H p`, its
`curlGradOfSecondDeriv`, `labelGrad mm ι G p`, its `curlOfGrad` and `labelVel mm ι v p`. The
hypothesis is the same statement at almost every point of space-time, for the modes
`modeSecondDeriv`, `modeGrad`, `modeVel` of a harmonic `ι`, with `|ι.2|` and `cylRadius`. -/
theorem angularModeBounds_of (hA : AngularModePointwise) : AngularModeBounds := by
  intro Γ P v G H g hv hP mm ι
  have hRot := Coercive.axialRotationHolds_proof
  obtain ⟨hlv, hlG, hlH⟩ := Coercive.perturbationLocalIntegrabilityHolds_proof Γ P v G H g hv
  set ξ := labelHarmonic mm ι with hξ
  have hgood := ((hA Γ P v G H g hv hP ξ).and (ae_integrable_orbit hRot hlv)).and
    ((ae_integrable_orbit hRot hlG).and (ae_integrable_orbit hRot hlH))
  rw [Measure.volume_eq_prod] at hgood
  obtain ⟨σ₀, hσ₀⟩ := (Measure.ae_ae_of_ae_prod hgood).exists
  have hhp : MeasurableSet halfPlane := measurableSet_Ioi.prod measurableSet_Ioi
  filter_upwards [ae_exists_rotation_planePoint_of_ae hσ₀, ae_restrict_mem hhp] with p hq hp
  obtain ⟨θ, ⟨hrel, hiv⟩, hiG, hiH⟩ := hq
  set y' := axialRot θ (planePoint p) with hy'
  have hy : axialRot (-θ) y' = planePoint p := by
    rw [hy', ← hRot.2.1, neg_add_cancel, hRot.2.2.1]
  have rv := modeVel_rotation_of hRot ξ (-θ) (z := (σ₀, y')) hiv
  have rG := modeGrad_rotation_of hRot ξ (-θ) (z := (σ₀, y')) hiG
  have rH := modeSecondDeriv_rotation_of hRot ξ (-θ) (z := (σ₀, y')) hiH
  simp only [hy] at rv rG rH
  have tv := modeVel_shift ξ hv.periodic_velocity σ₀ (planePoint p)
  have tG := modeGrad_shift ξ hv.periodic_gradient σ₀ (planePoint p)
  have tH := modeSecondDeriv_shift ξ hv.periodic_secondDeriv σ₀ (planePoint p)
  have n1 : cnormSq (labelVel mm ι v p) = cnormSq (modeVel ξ v σ₀ y') := by
    rw [← cnormSq_phase _ (Complex.norm_exp_ofReal_mul_I _) (labelVel mm ι v p), labelVel, ← tv, rv,
      cnormSq_phase _ (Complex.norm_exp_ofReal_mul_I _), cnormSq_rotC]
  have n2 : cnormSq (labelGrad mm ι G p) = cnormSq (modeGrad ξ G σ₀ y') := by
    rw [← cnormSq_phase _ (Complex.norm_exp_ofReal_mul_I _) (labelGrad mm ι G p), labelGrad, ← tG, rG,
      cnormSq_phase _ (Complex.norm_exp_ofReal_mul_I _), cnormSq_rotCMat]
  have n3 : cnormSq (labelHess mm ι H p) = cnormSq (modeSecondDeriv ξ H σ₀ y') := by
    rw [← cnormSq_phase _ (Complex.norm_exp_ofReal_mul_I _) (labelHess mm ι H p), labelHess, ← tH, rH,
      cnormSq_phase _ (Complex.norm_exp_ofReal_mul_I _), cnormSq_rotTensor]
  have n4 : cnormSq (curlOfGrad (labelGrad mm ι G p)) = cnormSq (curlOfGrad (modeGrad ξ G σ₀ y')) := by
    rw [← cnormSq_phase _ (Complex.norm_exp_ofReal_mul_I _) (curlOfGrad (labelGrad mm ι G p)), labelGrad, ← curlOfGrad_phase,
      ← tG, rG, curlOfGrad_phase, cnormSq_phase _ (Complex.norm_exp_ofReal_mul_I _), curlOfGrad_rotCMat, cnormSq_rotC]
  have n5 : cnormSq (curlGradOfSecondDeriv (labelHess mm ι H p)) = cnormSq (curlGradOfSecondDeriv (modeSecondDeriv ξ H σ₀ y')) := by
    rw [← cnormSq_phase _ (Complex.norm_exp_ofReal_mul_I _) (curlGradOfSecondDeriv (labelHess mm ι H p)), labelHess,
      ← curlGradOfSecondDeriv_phase, ← tH, rH, curlGradOfSecondDeriv_phase, cnormSq_phase _ (Complex.norm_exp_ofReal_mul_I _),
      curlGradOfSecondDeriv_rotTensor, cnormSq_rotCMat]
  have hr : p.1 = cylRadius y' := by
    rw [hy', (hRot.2.2.2.2 θ (planePoint p)).1, cylRadius_planePoint hp.1]
  rw [n1, n2, n3, n4, n5, hr]
  exact hrel

/-- The modes of a perturbation satisfy the angular relations almost everywhere on the half plane.
For a perturbation with period `P > 0`, an azimuth order `mm` and a label `ι`,
`AngularRelations |labelAzimuth mm ι| r` holds at almost every `p = (r, z)` for the norms of
`labelHess mm ι H p`, of its curl gradient, of `labelGrad mm ι G p`, of its curl and of
`labelVel mm ι v p`. The proof is `Breakdown.CertCell.TailBand.angularModeBounds_of` applied to
`Breakdown.CertCell.TailBand.angularModePointwise`. -/
theorem angularModeBounds : AngularModeBounds := angularModeBounds_of angularModePointwise

namespace Internal.AngularPlane

theorem axialRot_add_int_mul (n : ℤ) (φ : ℝ) (y : Space) :
    axialRot (φ + n * (2 * Real.pi)) y = axialRot φ y := by
  unfold axialRot
  rw [Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

end Internal.AngularPlane

open Internal.AngularPlane in
/-- For a measurable null set `N` of space and almost every `p` of the half plane, the set of angles
`φ` with `axialRot φ (planePoint p) ∈ N` is a null set. -/
theorem ae_volume_rotation_planePoint_eq_zero {N : Set Space} (hN : MeasurableSet N) (h0 : volume N = 0) :
    ∀ᵐ p ∂(volume.restrict halfPlane), volume {φ : ℝ | axialRot φ (planePoint p) ∈ N} = 0 := by
  have hmθ : Measurable (fun x : (ℝ × ℝ) × ℝ => N.indicator (1 : Space → ℝ≥0∞) (axialRot x.2 (planePoint x.1))) :=
    (measurable_one.indicator hN).comp continuous_orbitPlane.measurable
  have hmI : Measurable (fun p : ℝ × ℝ => ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi,
      N.indicator (1 : Space → ℝ≥0∞) (axialRot θ (planePoint p))) := hmθ.lintegral_prod_right'
  have h1 := lintegral_eq_cylindrical (N.indicator 1) (measurable_one.indicator hN)
  rw [lintegral_indicator_one hN, h0] at h1
  have hae := (lintegral_eq_zero_iff ((ENNReal.measurable_ofReal.comp measurable_fst).mul hmI)).1 h1.symm
  have hS : ∀ᵐ p ∂(volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ)),
      volume {φ : ℝ | axialRot φ (planePoint p) ∈ N} = 0 := by
    filter_upwards [hae, ae_restrict_mem (measurableSet_Ioi.prod MeasurableSet.univ)] with p hp hpS
    have hp1 : 0 < p.1 := hpS.1
    have hEm : MeasurableSet {φ : ℝ | axialRot φ (planePoint p) ∈ N} :=
      hN.preimage (continuous_orbitPlane.comp (continuous_const.prodMk continuous_id)).measurable
    have hI : ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi, N.indicator (1 : Space → ℝ≥0∞) (axialRot θ (planePoint p)) = 0 := by
      have hp' := hp
      simp only [Pi.mul_apply, Pi.zero_apply, mul_eq_zero] at hp'
      rcases hp' with h | h
      · simp only [Function.comp_apply, ENNReal.ofReal_eq_zero] at h
        linarith
      · exact h
    have hI' : volume ({φ : ℝ | axialRot φ (planePoint p) ∈ N} ∩ Set.Ioo (-Real.pi) Real.pi) = 0 := by
      rw [← Measure.restrict_apply hEm, ← lintegral_indicator_one hEm, ← hI]
      rfl
    refine volume_eq_zero_of_periodic (fun n φ => ?_) hI'
    simp only [Set.mem_ofPred_eq, axialRot_add_int_mul]
  exact ae_restrict_of_ae_restrict_of_subset (Set.prod_mono le_rfl (Set.subset_univ _)) hS

open Internal.AngularPlane in
theorem Internal.AngularPlane.quasiMeasurePreserving_of_eq (f : ((ℝ × ℝ) × ℝ) × ℝ → ℝ × Space)
    (hf : f = fun w => (w.1.2, axialRot w.2 (planePoint w.1.1))) :
    QuasiMeasurePreserving f
      (((volume.restrict halfPlane).prod (volume : Measure ℝ)).prod (volume : Measure ℝ)) volume := by
  have hfc : Continuous f := by
    have e : (fun w : ((ℝ × ℝ) × ℝ) × ℝ => (w.1.2, axialRot w.2 (planePoint w.1.1))) =
        fun w => (w.1.2, axialRot w.2 (w.1.1.1 • unitVector 0 + w.1.1.2 • unitVector 2)) := by
      funext w
      rw [planePoint_eq]
    rw [hf, e]
    unfold axialRot
    fun_prop
  refine ⟨hfc.measurable.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs hs0 => ?_⟩
  rw [Measure.map_apply hfc.measurable hs]
  rw [Measure.volume_eq_prod] at hs0
  have hτ := (Measure.measure_prod_null hs).1 hs0
  have hpre : MeasurableSet (f ⁻¹' s) := hfc.measurable hs
  have hg : Measurable (fun x : (ℝ × ℝ) × ℝ => volume (Prod.mk x ⁻¹' (f ⁻¹' s))) :=
    measurable_measure_prodMk_left hpre
  rw [Measure.prod_apply hpre, lintegral_eq_zero_iff hg]
  have hset : MeasurableSet {x : (ℝ × ℝ) × ℝ | volume (Prod.mk x ⁻¹' (f ⁻¹' s)) = 0} :=
    hg (measurableSet_singleton 0)
  have key : ∀ᵐ τ : ℝ, ∀ᵐ p ∂(volume.restrict halfPlane), volume (Prod.mk (p, τ) ⁻¹' (f ⁻¹' s)) = 0 := by
    filter_upwards [hτ] with τ hτ0
    have hsl : MeasurableSet (Prod.mk τ ⁻¹' s) := measurable_prodMk_left hs
    filter_upwards [ae_volume_rotation_planePoint_eq_zero hsl hτ0] with p hp
    rw [hf]
    exact hp
  have key2 : ∀ᵐ x ∂((volume.restrict halfPlane).prod (volume : Measure ℝ)),
      volume (Prod.mk x ⁻¹' (f ⁻¹' s)) = 0 := by
    rw [Measure.ae_prod_iff_ae_ae hset]
    exact (Measure.ae_ae_comm (p := fun (p : ℝ × ℝ) (τ : ℝ) => volume (Prod.mk (p, τ) ⁻¹' (f ⁻¹' s)) = 0)
      hset).2 key
  exact key2

/-- The map `(p, τ, φ) ↦ (τ, axialRot φ (planePoint p))` from the half plane times `ℝ × ℝ` to
`ℝ × Space` is quasi measure preserving. -/
theorem quasiMeasurePreserving_orbitPlane :
    QuasiMeasurePreserving (fun w : ((ℝ × ℝ) × ℝ) × ℝ => (w.1.2, axialRot w.2 (planePoint w.1.1)))
      (((volume.restrict halfPlane).prod (volume : Measure ℝ)).prod (volume : Measure ℝ)) volume :=
  Internal.AngularPlane.quasiMeasurePreserving_of_eq _ rfl

namespace Internal.AngularPlane

open Coercive.Internal.ModeRotation

/-- For an almost everywhere strongly measurable `u` on `ℝ × Space` and a continuous `Φ`, an orbit
average of `Φ` of `u` is measurable on the half plane. Precisely, `p ↦ ∫ τ in 0..1, ∫ φ in 0..2π,
expFactor ι τ φ * Φ φ (u (τ, axialRot φ (planePoint p)))` is almost everywhere strongly measurable
for the volume restricted to `halfPlane`. -/
theorem aestronglyMeasurable_orbitAverage {X : Type*} [NormedAddCommGroup X] {u : ℝ × Space → X}
    (hu : AEStronglyMeasurable u volume) (ι : ℤ × ℤ) (Φ : ℝ → X → ℝ)
    (hΦ : Continuous (fun q : ℝ × X => Φ q.1 q.2)) :
    AEStronglyMeasurable (fun p : ℝ × ℝ => ∫ τ in (0 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      expFactor ι τ φ * ((Φ φ (u (τ, axialRot φ (planePoint p))) : ℝ) : ℂ)) (volume.restrict halfPlane) := by
  obtain ⟨K, hKdef⟩ : ∃ K : ((ℝ × ℝ) × ℝ) × ℝ → ℂ, K = fun w =>
    expFactor ι w.1.2 w.2 * ((Φ w.2 (u (w.1.2, axialRot w.2 (planePoint w.1.1))) : ℝ) : ℂ) := ⟨_, rfl⟩
  have hK : AEStronglyMeasurable K (((volume.restrict halfPlane : Measure (ℝ × ℝ)).prod volume).prod volume) := by
    rw [hKdef]
    have h1 : AEStronglyMeasurable (fun w : ((ℝ × ℝ) × ℝ) × ℝ => u (w.1.2, axialRot w.2 (planePoint w.1.1)))
        (((volume.restrict halfPlane : Measure (ℝ × ℝ)).prod volume).prod volume) := hu.comp_quasiMeasurePreserving quasiMeasurePreserving_orbitPlane
    have h2 : AEStronglyMeasurable (fun w : ((ℝ × ℝ) × ℝ) × ℝ => (w, u (w.1.2, axialRot w.2 (planePoint w.1.1))))
        (((volume.restrict halfPlane : Measure (ℝ × ℝ)).prod volume).prod volume) := aestronglyMeasurable_id.prodMk h1
    have hc : Continuous (fun q : (((ℝ × ℝ) × ℝ) × ℝ) × X =>
        expFactor ι q.1.1.2 q.1.2 * ((Φ q.1.2 q.2 : ℝ) : ℂ)) :=
      ((continuous_expFactor ι).comp ((continuous_snd.comp (continuous_fst.comp continuous_fst)).prodMk
        (continuous_snd.comp continuous_fst))).mul
        (Complex.continuous_ofReal.comp (hΦ.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))
    have h3 := hc.comp_aestronglyMeasurable h2
    exact h3
  have hmu : ((volume.restrict halfPlane : Measure (ℝ × ℝ)).prod (volume.restrict (Set.Ioc (0 : ℝ) 1))).prod (volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi)))
      = (((volume.restrict halfPlane : Measure (ℝ × ℝ)).prod volume).prod volume).restrict
          ((Set.univ ×ˢ Set.Ioc (0 : ℝ) 1) ×ˢ Set.Ioc (0 : ℝ) (2 * Real.pi)) := by
    rw [← Measure.prod_restrict, ← Measure.prod_restrict, Measure.restrict_univ]
  have hK' : AEStronglyMeasurable K (((volume.restrict halfPlane : Measure (ℝ × ℝ)).prod (volume.restrict (Set.Ioc (0 : ℝ) 1))).prod
      (volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi)))) := by
    rw [hmu]
    exact hK.restrict
  have h3 := hK'.integral_prod_right'.integral_prod_right'
  have e : (fun p : ℝ × ℝ => ∫ τ in (0 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      expFactor ι τ φ * ((Φ φ (u (τ, axialRot φ (planePoint p))) : ℝ) : ℂ)) =
      fun p => ∫ τ in Set.Ioc (0 : ℝ) 1, ∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), K ((p, τ), φ) := by
    funext p
    rw [intervalIntegral.integral_of_le zero_le_one]
    congr 1
    funext τ
    rw [intervalIntegral.integral_of_le (by positivity), hKdef]
  rw [e]
  exact h3

end Internal.AngularPlane

open Internal.AngularPlane Coercive.Internal.ModeRotation in
/-- For a perturbation, `labelVel mm ι v`, `labelGrad mm ι G` and `labelHess mm ι H` are almost
everywhere strongly measurable on the half plane. -/
theorem aestronglyMeasurable_labelFields {Γ : Set Symmetry} {P : ℝ} {v : ℝ → Space → Space}
    {G : ℝ → Space → (Space →L[ℝ] Space)} {H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)}
    {g : ℝ → Space → Space} (hv : IsPerturbation Γ P v G H g) (mm : ℕ) (ι : ℤ × ℤ) :
    AEStronglyMeasurable (labelVel mm ι v) (volume.restrict halfPlane) ∧
      AEStronglyMeasurable (labelGrad mm ι G) (volume.restrict halfPlane) ∧
      AEStronglyMeasurable (labelHess mm ι H) (volume.restrict halfPlane) := by
  refine ⟨aestronglyMeasurable_pi_of_forall fun i => ?_, aestronglyMeasurable_pi_of_forall fun ij => ?_,
    aestronglyMeasurable_pi_of_forall fun ijl => ?_⟩
  · have hΦ : Continuous (fun q : ℝ × Space => axialRot (-q.1) q.2 i) := by
      unfold axialRot
      fun_prop
    have h := (aestronglyMeasurable_orbitAverage hv.measurable_velocity (labelHarmonic mm ι)
      (fun φ x => axialRot (-φ) x i) hΦ).const_mul (1 / (2 * Real.pi) : ℂ)
    refine h.congr (Eventually.of_forall fun p => ?_)
    simp only [labelVel, modeVel, modeAverage_eq, zero_add]
  · have hΦ : Continuous (fun q : ℝ × (Space →L[ℝ] Space) =>
        axialRot (-q.1) (q.2 (axialRot q.1 (unitVector ij.2))) ij.1) := by
      unfold axialRot
      fun_prop
    have h := (aestronglyMeasurable_orbitAverage hv.measurable_gradient (labelHarmonic mm ι)
      (fun φ x => axialRot (-φ) (x (axialRot φ (unitVector ij.2))) ij.1) hΦ).const_mul (1 / (2 * Real.pi) : ℂ)
    refine h.congr (Eventually.of_forall fun p => ?_)
    simp only [labelGrad, modeGrad, modeAverage_eq, zero_add]
  · have hΦ : Continuous (fun q : ℝ × (Space →L[ℝ] Space →L[ℝ] Space) =>
        axialRot (-q.1) (q.2 (axialRot q.1 (unitVector ijl.2.1)) (axialRot q.1 (unitVector ijl.2.2))) ijl.1) := by
      unfold axialRot
      fun_prop
    have h := (aestronglyMeasurable_orbitAverage hv.measurable_secondDeriv (labelHarmonic mm ι)
      (fun φ x => axialRot (-φ) (x (axialRot φ (unitVector ijl.2.1)) (axialRot φ (unitVector ijl.2.2))) ijl.1)
      hΦ).const_mul (1 / (2 * Real.pi) : ℂ)
    refine h.congr (Eventually.of_forall fun p => ?_)
    simp only [labelHess, modeSecondDeriv, modeAverage_eq, zero_add]

end TailBand

end CertCell

end Breakdown
