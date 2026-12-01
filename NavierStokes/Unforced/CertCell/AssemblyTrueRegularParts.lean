/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.CellCalculusStatements
public import NavierStokes.Unforced.CertCell.FormNegativeFinite
public import NavierStokes.Unforced.CertCell.ModeDensityBridgeLinksParts

/-!
# Measurability of modes on the half plane and square integrability of the cell profiles

A mode of a measurable field is an average over time and over the rotations about the axis, so it is
a measurable function of the point `(r, z)` of the half plane.
`Breakdown.CertCell.Assembly.Internal.TrueRegular.profile_regular` adds that, for a perturbation and
`m ≥ 1`, `r` times the squared profile of each label is integrable on a valid cell box, summably
over the labels. Further lemmas give the measurability of the densities, of the stretch term and of
the modes of the given field. `NavierStokes.Unforced.CertCell.AssemblyTrueRegular` composes these
lemmas into `TrueFieldRegular`.

## Motivation

Each part of the regularity statement of the assembly needs one lemma: the modes of a
perturbation are measurable functions of the point `(r, z)` of the half plane, the profile of
a label is square integrable on a cell, and the densities and the stretch term are measurable.
This module proves these lemmas. It serves the cell layer, which derives the coercive estimate
of an extended certificate from a cell system (question `unforced`).

## The idea

`planePoint (r, z)` is the point of `ℝ³` with cylindrical coordinates `(r, 0, z)`. A mode of a
measurable field is an average over time and over the rotations about the axis, so it is a
measurable function on the half plane. A cell rectangle lies in the open half plane up to a
null set, so the measurability passes to each cell. For the profile of the label `ι` on a cell
`B`, `r (|G_ι|² + |v_ι|²) ≤ r |G_ι|² + (r₂² + z₂²) r |v_ι|²/(r² + z²)` on `B`, where `r₂`, `z₂` are
the upper ends of `B`. The sums over `ι` of the integrals of the two terms over the half plane
are finite: the first by the Bessel inequality for the modes of the gradient, the second by
the Hardy inequality for the velocity. This gives integrability on the cell and summability
over `ι`. The density of a label is a measurable function of the point and of five norms of
modes, so it is measurable. The stretch form is measurable in the point, the time and the
angle because the given field has a weak second derivative.

## Main results

* **all** `Breakdown.CertCell.Assembly.Internal.TrueRegular.profile_regular`: for `m ≥ 1`, a
  perturbation `(v, G, H, g)` and a valid cell box `B`, each of the twelve components of
  `pairVec (gradArray m ι G p) (velArray m ι v p)` is measurable on `B.rect`, `r` times the sum
  of their squares is integrable on `B.rect`, and these integrals are summable over `ι`.
* **all** `Breakdown.CertCell.Assembly.Internal.TrueRegular.density_measurable_on`: for
  admissible weights, measurable bound data, a given field with a weak second derivative and a
  perturbation, the densities `D.labelDensity q v G H ι` and the mean stretch `D.meanStretch v G`
  are measurable on every set that lies in the half plane up to a null set.
* **all** `Breakdown.CertCell.Assembly.Internal.TrueRegular.aesm_stretch_integrand`: the
  stretch form at the point `(r, z)` rotated by the angle `φ`, at the time `τ`, is measurable on
  `S × [0, 1] × [0, 2π]` for such a set `S`.
* **all** `Breakdown.CertCell.Assembly.Internal.TrueRegular.given_modes_measurable`: the label
  modes of the gradient, of the second derivative, of the field and of the vorticity of a field
  with a weak second derivative are measurable on such a set.
* **general lemma** `Breakdown.CertCell.Assembly.Internal.TrueRegular.aesm_modeVel_plane`,
  `Breakdown.CertCell.Assembly.Internal.TrueRegular.aesm_modeGrad_plane`,
  `Breakdown.CertCell.Assembly.Internal.TrueRegular.aesm_modeSecond_plane`: each component of a
  mode of a measurable field, of a measurable gradient and of a measurable second derivative is
  a measurable function on the half plane.
* **general lemma** `Breakdown.CertCell.rect_ae_le_halfPlane` (in
  `NavierStokes.Unforced.CertCell.StatementDefsLemmas.Core`),
  `Breakdown.CertCell.Assembly.Internal.TrueRegular.restrict_ac`,
  `Breakdown.CertCell.Assembly.Internal.TrueRegular.inter_halfPlane_ae_le`: the rectangle of a valid
  cell box, and the part of any set in the half plane, lie in the half plane up to a null set; the
  volume restricted to such a set is absolutely continuous with respect to the volume restricted to
  the half plane.

There are further lemmas on the measurability of `planePoint`, of sums of squares and of
curls of measurable components, of the density as a function of its arguments and of the
stretch form.

## Relations

The two finite sums come from `Breakdown.CertCell.Internal.FormNegative.gradient_sum_lt_top`
and `Breakdown.CertCell.Internal.FormNegative.velocity_inverse_sum_lt_top`
(`NavierStokes.Unforced.CertCell.FormNegativeFinite`). The measurability of a mode on the half
plane is
`Breakdown.CertCell.TailBand.Internal.AngularPlane.aestronglyMeasurable_orbitAverage`, and the
measurability of the coefficients of the density is
`Breakdown.CertCell.Bridge.Internal.ModeDensityBridge.measurable_coefs`. The continuity of
the curl of a matrix is `Breakdown.Coercive.Internal.CurlEnergy.continuous_curlVec`.
`NavierStokes.Unforced.CertCell.AssemblyTrueRegular` composes the results;
`NavierStokes.Unforced.CertCell.AssemblyRowExpansionLongPiece` and
`NavierStokes.Unforced.CertCell.AssemblyRowExpansionRestError` use the measurability lemmas.

## What stays open

Nothing: the lemmas are proved as stated. They give measurability and integrability; no bound
of the cell layer is proved here.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace Breakdown

namespace CertCell

namespace Assembly

namespace Internal.TrueRegular

open CellCert.CellAnalysis CellCalculus

theorem measurable_planePoint : Measurable planePoint := Breakdown.CertCell.TailBand.Internal.AngularPlane.continuous_planePoint.measurable

theorem restrict_ac {S : Set (ℝ × ℝ)} (hS : S ≤ᵐ[volume] halfPlane) :
    volume.restrict S ≪ volume.restrict halfPlane :=
  (Measure.restrict_mono_ae hS).absolutelyContinuous

theorem aesm_cnormSq {α β : Type*} [Fintype β] [MeasurableSpace α] {μ : Measure α} {f : α → β → ℂ}
    (hf : ∀ b, AEStronglyMeasurable (fun x => f x b) μ) : AEStronglyMeasurable (fun x => cnormSq (f x)) μ := by
  unfold cnormSq
  exact Finset.aestronglyMeasurable_fun_sum _ fun b _ => ((hf b).norm).pow 2

theorem aesm_curlOfGrad' {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → Fin 3 × Fin 3 → ℂ}
    (hf : ∀ b, AEStronglyMeasurable (fun x => f x b) μ) (i : Fin 3) :
    AEStronglyMeasurable (fun x => curlOfGrad (f x) i) μ := by
  unfold curlOfGrad
  exact Finset.aestronglyMeasurable_fun_sum _ fun j _ => Finset.aestronglyMeasurable_fun_sum _ fun l _ =>
    aestronglyMeasurable_const.mul (hf (l, j))

theorem aesm_curlSecond {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → Fin 3 × Fin 3 × Fin 3 → ℂ} (hf : ∀ b, AEStronglyMeasurable (fun x => f x b) μ) (il : Fin 3 × Fin 3) :
    AEStronglyMeasurable (fun x => curlGradOfSecondDeriv (f x) il) μ := by
  unfold curlGradOfSecondDeriv
  exact Finset.aestronglyMeasurable_fun_sum _ fun j _ => Finset.aestronglyMeasurable_fun_sum _ fun l _ =>
    aestronglyMeasurable_const.mul (hf (l, il.2, j))

theorem aesm_modeVel_plane {v : ℝ → Space → Space}
    (hv : AEStronglyMeasurable (fun z : ℝ × Space => v z.1 z.2) volume) (ξ : ℤ × ℤ) (a : Fin 3) :
    AEStronglyMeasurable (fun p : ℝ × ℝ => modeVel ξ v 0 (planePoint p) a) (volume.restrict halfPlane) := by
  have h := (TailBand.Internal.AngularPlane.aestronglyMeasurable_orbitAverage hv ξ
    (fun φ x => axialRot (-φ) x a) (continuous_rotCoord a)).const_mul
      (1 / (2 * Real.pi) : ℂ)
  refine h.congr (Filter.Eventually.of_forall fun p => ?_)
  simp only [modeVel, modeAverage, Coercive.Internal.ModeRotation.expFactor, zero_add]

theorem aesm_modeGrad_plane {G : ℝ → Space → (Space →L[ℝ] Space)}
    (hG : AEStronglyMeasurable (fun z : ℝ × Space => G z.1 z.2) volume) (ξ : ℤ × ℤ) (ab : Fin 3 × Fin 3) :
    AEStronglyMeasurable (fun p : ℝ × ℝ => modeGrad ξ G 0 (planePoint p) ab) (volume.restrict halfPlane) := by
  have hc : Continuous (fun q : ℝ × (Space →L[ℝ] Space) =>
      axialRot (-q.1) (q.2 (axialRot q.1 (unitVector ab.2))) ab.1) := by
    unfold axialRot
    fun_prop
  have h := (TailBand.Internal.AngularPlane.aestronglyMeasurable_orbitAverage hG ξ
    (fun φ (A : Space →L[ℝ] Space) => axialRot (-φ) (A (axialRot φ (unitVector ab.2))) ab.1) hc).const_mul
      (1 / (2 * Real.pi) : ℂ)
  refine h.congr (Filter.Eventually.of_forall fun p => ?_)
  simp only [modeGrad, modeAverage, Coercive.Internal.ModeRotation.expFactor, zero_add]

theorem aesm_modeSecond_plane {H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)}
    (hH : AEStronglyMeasurable (fun z : ℝ × Space => H z.1 z.2) volume) (ξ : ℤ × ℤ)
    (ijl : Fin 3 × Fin 3 × Fin 3) :
    AEStronglyMeasurable (fun p : ℝ × ℝ => modeSecondDeriv ξ H 0 (planePoint p) ijl) (volume.restrict halfPlane) := by
  have hc : Continuous (fun q : ℝ × (Space →L[ℝ] Space →L[ℝ] Space) =>
      axialRot (-q.1) (q.2 (axialRot q.1 (unitVector ijl.2.1)) (axialRot q.1 (unitVector ijl.2.2))) ijl.1) := by
    unfold axialRot
    fun_prop
  have h := (TailBand.Internal.AngularPlane.aestronglyMeasurable_orbitAverage hH ξ
    (fun φ (B : Space →L[ℝ] Space →L[ℝ] Space) =>
      axialRot (-φ) (B (axialRot φ (unitVector ijl.2.1)) (axialRot φ (unitVector ijl.2.2))) ijl.1) hc).const_mul
      (1 / (2 * Real.pi) : ℂ)
  refine h.congr (Filter.Eventually.of_forall fun p => ?_)
  simp only [modeSecondDeriv, modeAverage, Coercive.Internal.ModeRotation.expFactor, zero_add]

theorem sum_pairVec_sq (s : Fin 3 → Fin 3 → ℂ) (w : Fin 3 → ℂ) :
    ∑ j, ‖pairVec s w j‖ ^ 2 = (∑ a, ∑ b, ‖s a b‖ ^ 2) + ∑ a, ‖w a‖ ^ 2 := by
  simp [Fin.sum_univ_succ, pairVec]
  ring

theorem bandSum_eq (m : ℕ) (ι : ℤ × ℤ) (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
    (p : ℝ × ℝ) :
    ∑ j, ‖pairVec (gradArray m ι G p) (velArray m ι v p) j‖ ^ 2 =
      cnormSq (modeGrad (labelHarmonic m ι) G 0 (planePoint p))
        + cnormSq (modeVel (labelHarmonic m ι) v 0 (planePoint p)) := by
  rw [sum_pairVec_sq]
  simp only [cnormSq, Fintype.sum_prod_type, gradArray, gradAt, labelGrad, velArray, velAt, labelVel]

theorem profile_point_le {B : CellBox} {p : ℝ × ℝ} (hp : p ∈ B.rect ∩ halfPlane) (a : ℝ) {b : ℝ}
    (hb : 0 ≤ b) :
    ENNReal.ofReal (p.1 * (a + b)) ≤ ENNReal.ofReal (a * p.1)
      + ENNReal.ofReal (B.r₂ ^ 2 + B.z₂ ^ 2) * ENNReal.ofReal (b / (p.1 ^ 2 + p.2 ^ 2) * p.1) := by
  obtain ⟨⟨⟨hr1, hr2⟩, hz1, hz2⟩, hr0, hz0⟩ := hp
  have hr0' : (0 : ℝ) < p.1 := hr0
  have hz0' : (0 : ℝ) < p.2 := hz0
  have hρ : 0 < p.1 ^ 2 + p.2 ^ 2 := by positivity
  have hρle : p.1 ^ 2 + p.2 ^ 2 ≤ B.r₂ ^ 2 + B.z₂ ^ 2 :=
    add_le_add (pow_le_pow_left₀ hr0'.le hr2 2) (pow_le_pow_left₀ hz0'.le hz2 2)
  have hq : 0 ≤ b / (p.1 ^ 2 + p.2 ^ 2) * p.1 := by positivity
  have key : b * p.1 ≤ (B.r₂ ^ 2 + B.z₂ ^ 2) * (b / (p.1 ^ 2 + p.2 ^ 2) * p.1) := by
    have e : b * p.1 = (p.1 ^ 2 + p.2 ^ 2) * (b / (p.1 ^ 2 + p.2 ^ 2) * p.1) := by
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_right hρle hq
  calc ENNReal.ofReal (p.1 * (a + b)) = ENNReal.ofReal (a * p.1 + b * p.1) := by
        congr 1
        ring
    _ ≤ ENNReal.ofReal (a * p.1) + ENNReal.ofReal (b * p.1) := ENNReal.ofReal_add_le
    _ ≤ ENNReal.ofReal (a * p.1) + ENNReal.ofReal ((B.r₂ ^ 2 + B.z₂ ^ 2) * (b / (p.1 ^ 2 + p.2 ^ 2) * p.1)) :=
        add_le_add le_rfl (ENNReal.ofReal_le_ofReal key)
    _ = _ := by rw [ENNReal.ofReal_mul (p := B.r₂ ^ 2 + B.z₂ ^ 2) (by positivity)]

theorem profile_bound {m : ℕ} {v : ℝ → Space → Space} {G : ℝ → Space → (Space →L[ℝ] Space)} {B : CellBox}
    (hB : IsCellBox B) (ι : ℤ × ℤ)
    (hGm : AEMeasurable (fun p => cnormSq (modeGrad (labelHarmonic m ι) G 0 (planePoint p)))
      (volume.restrict halfPlane)) :
    ∫⁻ p in B.rect, ENNReal.ofReal (p.1 * ∑ j, ‖pairVec (gradArray m ι G p) (velArray m ι v p) j‖ ^ 2)
      ≤ (∫⁻ p in halfPlane, ENNReal.ofReal (cnormSq (modeGrad (labelHarmonic m ι) G 0 (planePoint p)) * p.1))
        + ENNReal.ofReal (B.r₂ ^ 2 + B.z₂ ^ 2) * ∫⁻ p in halfPlane,
          ENNReal.ofReal (cnormSq (modeVel (labelHarmonic m ι) v 0 (planePoint p)) / (p.1 ^ 2 + p.2 ^ 2) * p.1) := by
  have hle : B.rect ≤ᵐ[volume] (B.rect ∩ halfPlane : Set (ℝ × ℝ)) := by
    have h := ae_subset_inter (Filter.EventuallySubset.refl (ae volume) B.rect) (rect_ae_le_halfPlane hB)
    rwa [Set.inter_self] at h
  calc ∫⁻ p in B.rect, ENNReal.ofReal (p.1 * ∑ j, ‖pairVec (gradArray m ι G p) (velArray m ι v p) j‖ ^ 2)
      ≤ ∫⁻ p in B.rect ∩ halfPlane,
          ENNReal.ofReal (p.1 * ∑ j, ‖pairVec (gradArray m ι G p) (velArray m ι v p) j‖ ^ 2) :=
        lintegral_mono_set' hle
    _ ≤ ∫⁻ p in B.rect ∩ halfPlane,
          (ENNReal.ofReal (cnormSq (modeGrad (labelHarmonic m ι) G 0 (planePoint p)) * p.1)
            + ENNReal.ofReal (B.r₂ ^ 2 + B.z₂ ^ 2) * ENNReal.ofReal
              (cnormSq (modeVel (labelHarmonic m ι) v 0 (planePoint p)) / (p.1 ^ 2 + p.2 ^ 2) * p.1)) := by
        refine setLIntegral_mono' ((CellCert.CellAnalysis.rect_meas B).inter measurableSet_halfPlane)
          fun p hp => ?_
        rw [bandSum_eq]
        exact profile_point_le hp _ (cnorm_nonneg _)
    _ ≤ ∫⁻ p in halfPlane,
          (ENNReal.ofReal (cnormSq (modeGrad (labelHarmonic m ι) G 0 (planePoint p)) * p.1)
            + ENNReal.ofReal (B.r₂ ^ 2 + B.z₂ ^ 2) * ENNReal.ofReal
              (cnormSq (modeVel (labelHarmonic m ι) v 0 (planePoint p)) / (p.1 ^ 2 + p.2 ^ 2) * p.1)) :=
        lintegral_mono_set Set.inter_subset_right
    _ = _ := by
        have hm1 : AEMeasurable (fun p : ℝ × ℝ =>
            ENNReal.ofReal (cnormSq (modeGrad (labelHarmonic m ι) G 0 (planePoint p)) * p.1))
            (volume.restrict halfPlane) := (hGm.mul measurable_fst.aemeasurable).ennreal_ofReal
        rw [lintegral_add_left' hm1,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

/-- For `m ≥ 1`, a perturbation `(v, G, H, g)` and a valid cell box `B`, the profile of each label
`ι` is square integrable on the cell with the weight `r`. Each of the twelve components of
`pairVec (gradArray m ι G p) (velArray m ι v p)` is measurable on `B.rect`, and `r` times the sum of
their squares is integrable on `B.rect`. These integrals are summable over `ι`. -/
theorem profile_regular {m : ℕ} (hm : 1 ≤ m) {Γ : Set Symmetry} {P : ℝ} {v : ℝ → Space → Space}
    {G : ℝ → Space → (Space →L[ℝ] Space)} {H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)}
    {g : ℝ → Space → Space} (hv : IsPerturbation Γ P v G H g) {B : CellBox} (hB : IsCellBox B) :
    (∀ ι, (∀ j, AEStronglyMeasurable (fun p => pairVec (gradArray m ι G p) (velArray m ι v p) j)
        (volume.restrict B.rect)) ∧
      IntegrableOn (fun p => p.1 * ∑ j, ‖pairVec (gradArray m ι G p) (velArray m ι v p) j‖ ^ 2) B.rect) ∧
    Summable (fun ι : ℤ × ℤ =>
      ∫ p in B.rect, p.1 * ∑ j, ‖pairVec (gradArray m ι G p) (velArray m ι v p) j‖ ^ 2) := by
  have hac := restrict_ac (rect_ae_le_halfPlane hB)
  have hcomp : ∀ ι j, AEStronglyMeasurable (fun p => pairVec (gradArray m ι G p) (velArray m ι v p) j)
      (volume.restrict B.rect) := fun ι j =>
    CellCert.CellAnalysis.aesm_pairVec (s := fun p => gradArray m ι G p) (w := fun p => velArray m ι v p)
      (fun a b => (aesm_modeGrad_plane hv.measurable_gradient (labelHarmonic m ι) (a, b)).mono_ac hac)
      (fun a => (aesm_modeVel_plane hv.measurable_velocity (labelHarmonic m ι) a).mono_ac hac) j
  have hS : ∀ ι, AEStronglyMeasurable
      (fun p : ℝ × ℝ => p.1 * ∑ j, ‖pairVec (gradArray m ι G p) (velArray m ι v p) j‖ ^ 2)
      (volume.restrict B.rect) := fun ι =>
    measurable_fst.aestronglyMeasurable.mul
      (Finset.aestronglyMeasurable_fun_sum _ fun j _ => ((hcomp ι j).norm).pow 2)
  have hnn : ∀ ι, 0 ≤ᵐ[volume.restrict B.rect]
      (fun p : ℝ × ℝ => p.1 * ∑ j, ‖pairVec (gradArray m ι G p) (velArray m ι v p) j‖ ^ 2) := fun ι =>
    (ae_restrict_iff' (CellCert.CellAnalysis.rect_meas B)).2 (Filter.Eventually.of_forall fun p hp =>
      mul_nonneg (hB.r_order.1.trans hp.1.1) (Finset.sum_nonneg fun j _ => sq_nonneg _))
  have hGm : ∀ ι, AEMeasurable (fun p => cnormSq (modeGrad (labelHarmonic m ι) G 0 (planePoint p)))
      (volume.restrict halfPlane) := fun ι =>
    (aesm_cnormSq fun ab => aesm_modeGrad_plane hv.measurable_gradient (labelHarmonic m ι) ab).aemeasurable
  have hA := Internal.FormNegative.gradient_sum_lt_top m hm hv
  have hV := Internal.FormNegative.velocity_inverse_sum_lt_top m hm hv
  have htot : ∑' ι : ℤ × ℤ, ∫⁻ p in B.rect,
      ENNReal.ofReal (p.1 * ∑ j, ‖pairVec (gradArray m ι G p) (velArray m ι v p) j‖ ^ 2) < ⊤ := by
    calc _ ≤ ∑' ι : ℤ × ℤ, ((∫⁻ p in halfPlane,
            ENNReal.ofReal (cnormSq (modeGrad (labelHarmonic m ι) G 0 (planePoint p)) * p.1))
          + ENNReal.ofReal (B.r₂ ^ 2 + B.z₂ ^ 2) * ∫⁻ p in halfPlane,
            ENNReal.ofReal (cnormSq (modeVel (labelHarmonic m ι) v 0 (planePoint p)) / (p.1 ^ 2 + p.2 ^ 2) * p.1)) :=
          tsum_le_tsum fun ι => profile_bound hB ι (hGm ι)
      _ = (∑' ι : ℤ × ℤ, ∫⁻ p in halfPlane,
            ENNReal.ofReal (cnormSq (modeGrad (labelHarmonic m ι) G 0 (planePoint p)) * p.1))
          + ENNReal.ofReal (B.r₂ ^ 2 + B.z₂ ^ 2) * ∑' ι : ℤ × ℤ, ∫⁻ p in halfPlane,
            ENNReal.ofReal (cnormSq (modeVel (labelHarmonic m ι) v 0 (planePoint p)) / (p.1 ^ 2 + p.2 ^ 2) * p.1) := by
          rw [tsum_add, ENNReal.tsum_mul_left]
      _ < ⊤ := ENNReal.add_lt_top.2 ⟨hA, ENNReal.mul_lt_top ENNReal.ofReal_lt_top hV⟩
  have hfin : ∀ ι : ℤ × ℤ, ∫⁻ p in B.rect,
      ENNReal.ofReal (p.1 * ∑ j, ‖pairVec (gradArray m ι G p) (velArray m ι v p) j‖ ^ 2) < ⊤ :=
    fun ι => lt_of_le_of_lt (le_tsum (fun ι : ℤ × ℤ => ∫⁻ p in B.rect,
      ENNReal.ofReal (p.1 * ∑ j, ‖pairVec (gradArray m ι G p) (velArray m ι v p) j‖ ^ 2)) ι) htot
  refine ⟨fun ι => ⟨hcomp ι, hS ι, (hasFiniteIntegral_iff_ofReal (hnn ι)).2 (hfin ι)⟩, ?_⟩
  have e : (fun ι : ℤ × ℤ => ∫ p in B.rect, p.1 * ∑ j, ‖pairVec (gradArray m ι G p) (velArray m ι v p) j‖ ^ 2)
      = fun ι => (∫⁻ p in B.rect,
          ENNReal.ofReal (p.1 * ∑ j, ‖pairVec (gradArray m ι G p) (velArray m ι v p) j‖ ^ 2)).toReal :=
    funext fun ι => integral_eq_lintegral_of_nonneg_ae (hnn ι) (hS ι)
  rw [e]
  exact ENNReal.summable_toReal htot.ne

theorem measurable_modeDensity_joint {C : Type} {nE nM : ℕ} (m : PieceWeights C nE nM) (P : ℝ)
    (h : HarmonicBounds) (w : Space → ℝ) (ξ : ℤ × ℤ)
    (s1 : Measurable fun y => m.shareHat h ξ y) (s2 : Measurable fun y => m.coefA P h ξ y)
    (s3 : Measurable fun y => m.coefAA h w ξ y) (s4 : Measurable fun y => m.coefB P h ξ y)
    (hD : Measurable (m.convD (m.classOf ξ))) (hZ : Measurable (m.convZ (m.classOf ξ))) :
    Measurable (fun t : Space × ℝ × ℝ × ℝ × ℝ × ℝ =>
      m.modeDensity P h w ξ t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2) := by
  unfold PieceWeights.modeDensity
  fun_prop

theorem aesm_labelDensity_half {k : ℕ} {C : Type} {nE nM : ℕ} (D : CellLayerData k C nE nM)
    {q : Fin k → ℝ} {w₀ e₁ e₂ e₃ : ℝ}
    (hadm : CoerciveWeak.IsAdmissibleWeak (D.pieces q) (D.cert.period q) (D.bounds q) D.cert.weightFn D.given
      D.givenHess w₀ e₁ e₂ e₃)
    (hb : Bridge.HasMeasurableBoundData (D.pieces q) (D.bounds q)) {v : ℝ → Space → Space}
    {G : ℝ → Space → (Space →L[ℝ] Space)} {H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)}
    (hvm : AEStronglyMeasurable (fun z : ℝ × Space => v z.1 z.2) volume)
    (hGm : AEStronglyMeasurable (fun z : ℝ × Space => G z.1 z.2) volume)
    (hHm : AEStronglyMeasurable (fun z : ℝ × Space => H z.1 z.2) volume) (ι : ℤ × ℤ) :
    AEStronglyMeasurable (D.labelDensity q v G H ι) (volume.restrict halfPlane) := by
  obtain ⟨s1, s2, s3, s4⟩ := Bridge.Internal.ModeDensityBridge.measurable_coefs (D.pieces q) (D.cert.period q)
    (D.bounds q) D.cert.weightFn hadm hb (labelHarmonic D.azimuthOrder ι)
  have hD : Measurable ((D.pieces q).convD ((D.pieces q).classOf (labelHarmonic D.azimuthOrder ι))) :=
    (hadm.convD_smooth _).continuous.measurable
  have hZ : Measurable ((D.pieces q).convZ ((D.pieces q).classOf (labelHarmonic D.azimuthOrder ι))) :=
    (hadm.convZ_smooth _).continuous.measurable
  have J := measurable_modeDensity_joint (D.pieces q) (D.cert.period q) (D.bounds q) D.cert.weightFn
    (labelHarmonic D.azimuthOrder ι) s1 s2 s3 s4 hD hZ
  have X2 : AEMeasurable (fun p => Real.sqrt (cnormSq (modeSecondDeriv (labelHarmonic D.azimuthOrder ι) H 0 (planePoint p))))
      (volume.restrict halfPlane) :=
    (Real.continuous_sqrt.comp_aestronglyMeasurable
      (aesm_cnormSq fun b => aesm_modeSecond_plane hHm _ b)).aemeasurable
  have Xc : AEMeasurable (fun p => Real.sqrt (cnormSq (curlGradOfSecondDeriv
      (modeSecondDeriv (labelHarmonic D.azimuthOrder ι) H 0 (planePoint p))))) (volume.restrict halfPlane) :=
    (Real.continuous_sqrt.comp_aestronglyMeasurable
      (aesm_cnormSq fun il => aesm_curlSecond (fun b => aesm_modeSecond_plane hHm _ b) il)).aemeasurable
  have X1 : AEMeasurable (fun p => Real.sqrt (cnormSq (modeGrad (labelHarmonic D.azimuthOrder ι) G 0 (planePoint p))))
      (volume.restrict halfPlane) :=
    (Real.continuous_sqrt.comp_aestronglyMeasurable
      (aesm_cnormSq fun b => aesm_modeGrad_plane hGm _ b)).aemeasurable
  have Xo : AEMeasurable (fun p => Real.sqrt (cnormSq (curlOfGrad
      (modeGrad (labelHarmonic D.azimuthOrder ι) G 0 (planePoint p))))) (volume.restrict halfPlane) :=
    (Real.continuous_sqrt.comp_aestronglyMeasurable
      (aesm_cnormSq fun i => aesm_curlOfGrad' (fun b => aesm_modeGrad_plane hGm _ b) i)).aemeasurable
  have X0 : AEMeasurable (fun p => Real.sqrt (cnormSq (modeVel (labelHarmonic D.azimuthOrder ι) v 0 (planePoint p))))
      (volume.restrict halfPlane) :=
    (Real.continuous_sqrt.comp_aestronglyMeasurable
      (aesm_cnormSq fun b => aesm_modeVel_plane hvm _ b)).aemeasurable
  have hT := J.comp_aemeasurable (measurable_planePoint.aemeasurable.prodMk
    (X2.prodMk (Xc.prodMk (X1.prodMk (Xo.prodMk X0)))))
  exact hT.aestronglyMeasurable

theorem aesm_orbit_stretch {W : ℝ → Space → Space} {HW : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)} {B : ℝ}
    (hW : CoerciveWeak.IsWeakSecondDerivState W HW B) {v : ℝ → Space → Space} {G : ℝ → Space → (Space →L[ℝ] Space)}
    (hvm : AEStronglyMeasurable (fun z : ℝ × Space => v z.1 z.2) volume)
    (hGm : AEStronglyMeasurable (fun z : ℝ × Space => G z.1 z.2) volume) :
    AEStronglyMeasurable (fun w : ((ℝ × ℝ) × ℝ) × ℝ =>
        CoerciveWeak.stretchFormWith W HW v G w.1.2 (axialRot w.2 (planePoint w.1.1)))
      (((volume.restrict halfPlane).prod (volume : Measure ℝ)).prod (volume : Measure ℝ)) := by
  have h1 : AEStronglyMeasurable (fun z : ℝ × Space => CoerciveWeak.stretchFormWith W HW v G z.1 z.2) volume :=
    (CoerciveWeak.Internal.AbsorbStep.aem_stretchFormWith W v G HW hW hvm hGm).aestronglyMeasurable
  have h2 := h1.comp_quasiMeasurePreserving TailBand.quasiMeasurePreserving_orbitPlane
  exact h2

theorem aesm_meanStretch {k : ℕ} {C : Type} {nE nM : ℕ} (D : CellLayerData k C nE nM) {B : ℝ}
    (hW : CoerciveWeak.IsWeakSecondDerivState D.given D.givenHess B) {v : ℝ → Space → Space}
    {G : ℝ → Space → (Space →L[ℝ] Space)}
    (hvm : AEStronglyMeasurable (fun z : ℝ × Space => v z.1 z.2) volume)
    (hGm : AEStronglyMeasurable (fun z : ℝ × Space => G z.1 z.2) volume) {S : Set (ℝ × ℝ)}
    (hS : S ≤ᵐ[volume] halfPlane) :
    AEStronglyMeasurable (D.meanStretch v G) (volume.restrict S) := by
  have h0 := aesm_orbit_stretch hW hvm hGm
  have hac : ((volume.restrict S).prod (volume.restrict (Set.Ioc (0 : ℝ) 1))).prod
      (volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi)))
      ≪ ((volume.restrict halfPlane).prod (volume : Measure ℝ)).prod (volume : Measure ℝ) :=
    ((restrict_ac hS).prod Measure.restrict_le_self.absolutelyContinuous).prod
      Measure.restrict_le_self.absolutelyContinuous
  have h1 := (h0.mono_ac hac).integral_prod_right'
  have h2 := h1.integral_prod_right'
  refine (h2.const_mul (1 / (2 * Real.pi))).congr (Filter.Eventually.of_forall fun p => ?_)
  simp only [CellLayerData.meanStretch, intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]

/-- The stretch form `stretchFormWith W HW v G` at the time `τ` and at the point `(r, z)` rotated by
the angle `φ` is measurable on `S × [0, 1] × [0, 2π]`. Here `W` has the weak second derivative `HW`,
`v` and `G` are measurable, and `S` is a set that lies in the half plane up to a null set. -/
theorem aesm_stretch_integrand {W : ℝ → Space → Space} {HW : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)}
    {B : ℝ} (hW : CoerciveWeak.IsWeakSecondDerivState W HW B) {v : ℝ → Space → Space}
    {G : ℝ → Space → (Space →L[ℝ] Space)}
    (hvm : AEStronglyMeasurable (fun z : ℝ × Space => v z.1 z.2) volume)
    (hGm : AEStronglyMeasurable (fun z : ℝ × Space => G z.1 z.2) volume) {S : Set (ℝ × ℝ)}
    (hS : S ≤ᵐ[volume] halfPlane) :
    AEStronglyMeasurable (fun z : (ℝ × ℝ) × ℝ × ℝ =>
        CoerciveWeak.stretchFormWith W HW v G z.2.1 (axialRot z.2.2 (planePoint z.1)))
      ((volume.restrict S).prod
        ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod (volume.restrict (Set.Icc (0 : ℝ) (2 * Real.pi))))) := by
  have h0 := aesm_orbit_stretch hW hvm hGm
  have hmp := MeasurePreserving.symm MeasurableEquiv.prodAssoc
    (measurePreserving_prodAssoc (volume.restrict halfPlane) (volume : Measure ℝ) (volume : Measure ℝ))
  have h1 := h0.comp_measurePreserving hmp
  have hac : (volume.restrict S).prod
        ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod (volume.restrict (Set.Icc (0 : ℝ) (2 * Real.pi))))
      ≪ (volume.restrict halfPlane).prod ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
    (restrict_ac hS).prod (Measure.restrict_le_self.absolutelyContinuous.prod
      Measure.restrict_le_self.absolutelyContinuous)
  exact (h1.mono_ac hac).congr (Filter.Eventually.of_forall fun z => rfl)

/-- For a field `W` with weak second derivative `HW`, the label modes of `W`, of its gradient, of
`HW` and of its vorticity are measurable on the half plane. More precisely, they are measurable on
every set that lies in the half plane up to a null set. -/
theorem given_modes_measurable {W : ℝ → Space → Space} {HW : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)}
    {B : ℝ} (hW : CoerciveWeak.IsWeakSecondDerivState W HW B) (m : ℕ) {S : Set (ℝ × ℝ)}
    (hS : S ≤ᵐ[volume] halfPlane) (α : ℤ × ℤ) :
    (∀ a b, AEStronglyMeasurable (fun p => labelGrad m α (gradField W) p (a, b)) (volume.restrict S)) ∧
    (∀ a b c, AEStronglyMeasurable (fun p => labelHess m α HW p (a, b, c)) (volume.restrict S)) ∧
    (∀ a, AEStronglyMeasurable (fun p => labelVel m α W p a) (volume.restrict S)) ∧
    (∀ a, AEStronglyMeasurable (fun p => labelVel m α (vorticityOf W) p a) (volume.restrict S)) := by
  have hac := restrict_ac hS
  have hd : Continuous (fun z : ℝ × Space => fderiv ℝ (W z.1) z.2) :=
    continuous_slice_fderiv hW.smooth
  have hg : AEStronglyMeasurable (fun z : ℝ × Space => gradField W z.1 z.2) volume := hd.aestronglyMeasurable
  have hv : AEStronglyMeasurable (fun z : ℝ × Space => W z.1 z.2) volume :=
    hW.smooth.continuous.aestronglyMeasurable
  have hc : AEStronglyMeasurable (fun z : ℝ × Space => vorticityOf W z.1 z.2) volume :=
    (Breakdown.Coercive.Internal.CurlEnergy.continuous_curlVec.comp hd).aestronglyMeasurable
  exact ⟨fun a b => (aesm_modeGrad_plane hg _ (a, b)).mono_ac hac,
    fun a b c => (aesm_modeSecond_plane hW.secondDeriv_measurable _ (a, b, c)).mono_ac hac,
    fun a => (aesm_modeVel_plane hv _ a).mono_ac hac,
    fun a => (aesm_modeVel_plane hc _ a).mono_ac hac⟩

/-- The densities `D.labelDensity q v G H ι` and the mean stretch `D.meanStretch v G` are measurable
on every set that lies in the half plane up to a null set. The hypotheses are admissible weights
(`IsAdmissibleWeak`), measurable bound data, a given field with a weak second derivative and a
perturbation `(v, G, H, g)`. -/
theorem density_measurable_on {k : ℕ} {C : Type} {nE nM : ℕ} (D : CellLayerData k C nE nM)
    {q : Fin k → ℝ} {w₀ e₁ e₂ e₃ : ℝ}
    (hadm : CoerciveWeak.IsAdmissibleWeak (D.pieces q) (D.cert.period q) (D.bounds q) D.cert.weightFn D.given
      D.givenHess w₀ e₁ e₂ e₃)
    (hb : Bridge.HasMeasurableBoundData (D.pieces q) (D.bounds q)) {B : ℝ}
    (hW : CoerciveWeak.IsWeakSecondDerivState D.given D.givenHess B) {Γ : Set Symmetry} {P : ℝ}
    {v : ℝ → Space → Space} {G : ℝ → Space → (Space →L[ℝ] Space)}
    {H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)} {g : ℝ → Space → Space}
    (hv : IsPerturbation Γ P v G H g) {S : Set (ℝ × ℝ)} (hS : S ≤ᵐ[volume] halfPlane) :
    (∀ ι, AEStronglyMeasurable (D.labelDensity q v G H ι) (volume.restrict S)) ∧
      AEStronglyMeasurable (D.meanStretch v G) (volume.restrict S) :=
  ⟨fun ι => (aesm_labelDensity_half D hadm hb hv.measurable_velocity hv.measurable_gradient
      hv.measurable_secondDeriv ι).mono_ac (restrict_ac hS),
    aesm_meanStretch D hW hv.measurable_velocity hv.measurable_gradient hS⟩

theorem inter_halfPlane_ae_le (T : Set (ℝ × ℝ)) : (T ∩ halfPlane : Set (ℝ × ℝ)) ≤ᵐ[volume] halfPlane :=
  Filter.Eventually.of_forall fun _ hp => hp.2

end Internal.TrueRegular

end Assembly

end CertCell

end Breakdown
