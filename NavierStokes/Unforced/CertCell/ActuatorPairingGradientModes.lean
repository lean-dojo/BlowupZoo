/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.TopStatements
public import NavierStokes.Unforced.Cert.CoerciveModeRotation
public import NavierStokes.Unforced.Cert.CoerciveModeL2
public import NavierStokes.Unforced.Cert.CoerciveSmoothApproxLimitsWhole
public import NavierStokes.Unforced.Cert.CoerciveTestDensityProof
public import NavierStokes.Unforced.Cert.CoerciveBordered
public import NavierStokes.Unforced.Cert.CoercivePieceField

/-!
# The solenoidal part of a field has no mode that the field does not have

Passing to the solenoidal part of a field creates no new modes in time and in the angle about the
axis. We prove `Breakdown.CertCell.Internal.ActuatorPairingGradient.solenoidalPart_modeVel_ae_zero`:
if `Q` is the solenoidal part of `F`, also after every time shift and axial rotation, and the mode
`ι` of `F` vanishes almost everywhere, then so does the mode `ι` of `Q`.
`Breakdown.CertCell.multiplierField_pairing_gradient_part` uses it to see that the solenoidal part
of an actuator has no modes in the mu pieces.

## Motivation

In the pairing formula of a multiplier field some terms contain the modes of the test field,
its Fourier coefficients in the time and in the angle about the axis. An actuator has no
modes with labels in the pieces called mu. The proof replaces the actuator by its solenoidal
part and needs that this part has no such modes either. This module proves it. It serves the
coercive clause in the cell layer (question `unforced`), chain cell.

## The idea

The pairing of a mode of `X` with a bounded field `Y` of bounded support is an average,
over shifts `τ` of the time and rotations `φ` about the axis, of the pairings of the moved
field with `Y`, weighted by the character of the mode. If the solenoidal part commutes with
these motions, the pairings of the moved `Q` with test fields are those of the moved `F`,
and its pairings with gradients vanish. So if a mode of `F` vanishes, the same mode of `Q`
is orthogonal to all test fields and to all gradients, which together are dense. Hence it
vanishes.

## Main results

* **all** `Breakdown.CertCell.Internal.ActuatorPairingGradient.solenoidalPart_modeVel_ae_zero`:
  let `F` be square integrable over a period with solenoidal part `Q`, and let the moved
  field of `Q` be the solenoidal part of the moved field of `F` for every shift and rotation.
  If the mode `ι` of `F` vanishes almost everywhere, so does the mode `ι` of `Q`.
* **all** `Breakdown.CertCell.Internal.ActuatorPairingGradient.modePair_eq`,
  `Breakdown.CertCell.Internal.ActuatorPairingGradient.modeVel_pair_ae`: for a square
  integrable `X` and a bounded measurable `Y` of bounded support, the integral over a period
  of `∑ᵢ (modeVel ι X)ᵢ Yᵢ` is the average over `(τ, φ)` of the pairings of the moved `X`
  with `Y`, times the character; and the pointwise form of this identity.
* **general lemma** `Breakdown.CertCell.ae_off_axis` (in
  `NavierStokes.Unforced.CertCell.StatementDefsLemmas.Core`),
  `Breakdown.CertCell.Internal.ActuatorPairingGradient.ae_off_axis_joint`: almost every point of
  `ℝ³`, and of `ℝ × ℝ³`, is off the axis.
* **general lemma**
  `Breakdown.CertCell.Internal.ActuatorPairingGradient.locallyIntegrable_of_square`: a field that is
  square integrable over a period is locally integrable on `ℝ × ℝ³`.
* **all** `Breakdown.CertCell.Internal.ActuatorPairingGradient.modeVel_periodic`,
  `Breakdown.CertCell.Internal.ActuatorPairingGradient.periodLIntegral_cnormSq_lt_top`: a
  mode of a field of period one has period one, and a mode of a square integrable field is
  square integrable over a period.

The other 18 public declarations are steps of these proofs.

## Relations

The module uses `Breakdown.Coercive.gradSolenoidalDensityHolds_proof`, the density of
gradients and test fields, and the lemmas on modes of
`NavierStokes.Unforced.Cert.CoerciveModeRotation` and `NavierStokes.Unforced.Cert.CoerciveModeL2`.
Its only importer is `NavierStokes.Unforced.CertCell.ActuatorPairingGradientDensity`; the main
lemma is used by `Breakdown.CertCell.multiplierField_pairing_gradient_part`.

## What stays open

Nothing: the lemma is proved as stated. That the solenoidal part commutes with shifts and
rotations is a hypothesis of the lemma; the caller takes it from
`Breakdown.CoerciveWeak.solenoidalModeHolds_closed`.
-/

@[expose] public section

open scoped ENNReal
open MeasureTheory

noncomputable section

namespace Breakdown

namespace CertCell

namespace Internal.ActuatorPairingGradient

open Coercive.ModeL2Internal Coercive.Internal.ModeRotation

/-- A measurable field of period one in time that is square integrable over a period is locally
integrable on `ℝ × ℝ³`. -/
theorem locallyIntegrable_of_square {X : ℝ → Space → Space} (hX : IsSquareField X) :
    LocallyIntegrable (fun z : ℝ × Space => X z.1 z.2) volume := by
  have hn := locallyIntegrable_of_periodic_sq (fun σ y => ‖X σ y‖)
    hX.1.norm (fun σ y => by simp only [hX.2.1 σ y]) hX.2.2
  exact hn.mono hX.1 (Filter.Eventually.of_forall fun z => by simp)

theorem ae_off_axis_joint : ∀ᵐ z : ℝ × Space, (pointPlane z.2).1 ≠ 0 := by
  rw [Measure.volume_eq_prod]
  exact QuasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_snd) ae_off_axis

theorem slab_eq_restrict : slab = (volume : Measure (ℝ × Space)).restrict (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) :=
  (restrict_eq_prod).symm

theorem slab_prod_eq :
    slab.prod boxMeasure = ((volume : Measure (ℝ × Space)).prod boxMeasure).restrict
      ((Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) ×ˢ Set.univ) := by
  rw [slab_eq_restrict, ← Measure.prod_restrict, Measure.restrict_univ]

theorem slab_prod_le : slab.prod boxMeasure ≤ (volume : Measure (ℝ × Space)).prod boxMeasure := by
  rw [slab_prod_eq]
  exact Measure.restrict_le_self

theorem integrable_orbit_norm {X : ℝ → Space → Space} (hX : IsSquareField X) (R : ℝ) :
    Integrable (fun w : (ℝ × Space) × (ℝ × ℝ) =>
      (Set.Icc (-2 : ℝ) 3 ×ˢ Metric.closedBall (0 : Space) R).indicator (fun z : ℝ × Space => ‖X z.1 z.2‖)
        (orbitMap w.2 w.1)) ((volume : Measure (ℝ × Space)).prod boxMeasure) := by
  set S : Set (ℝ × Space) := Set.Icc (-2 : ℝ) 3 ×ˢ Metric.closedBall (0 : Space) R with hSdef
  have hSm : MeasurableSet S := measurableSet_Icc.prod Metric.isClosed_closedBall.measurableSet
  have hSfin : (volume : Measure (ℝ × Space)) S ≠ ⊤ :=
    (isCompact_Icc.prod (isCompact_closedBall (0 : Space) R)).measure_lt_top.ne
  have hfin : IsFiniteMeasure ((volume : Measure (ℝ × Space)).restrict S) := isFiniteMeasure_restrict.2 hSfin
  have hL2 : MemLp (fun z : ℝ × Space => X z.1 z.2) 2 ((volume : Measure (ℝ × Space)).restrict S) := by
    have h := (Coercive.Internal.SmoothApprox.period_indicator_memLp hX.1 hX.2.1 hX.2.2).restrict S
    refine h.ae_eq ?_
    filter_upwards [ae_restrict_mem hSm] with z hz
    exact Set.indicator_of_mem (Set.mk_mem_prod hz.1 (Set.mem_univ _)) _
  have hu : Integrable (S.indicator (fun z : ℝ × Space => ‖X z.1 z.2‖)) volume := by
    rw [integrable_indicator_iff hSm]
    exact (hL2.integrable one_le_two).norm
  have h2 : Integrable (fun w : (ℝ × ℝ) × (ℝ × Space) => S.indicator (fun z : ℝ × Space => ‖X z.1 z.2‖) w.2)
      (boxMeasure.prod volume) := by
    have := (integrable_const (1 : ℝ) (μ := boxMeasure)).mul_prod hu
    simpa using this
  have hS : MeasurePreserving (fun w : (ℝ × ℝ) × (ℝ × Space) => (w.1, orbitMap w.1 w.2))
      (boxMeasure.prod volume) (boxMeasure.prod volume) :=
    (MeasurePreserving.id boxMeasure).skew_product continuous_orbitMap.measurable
      (Filter.Eventually.of_forall fun p => (measurePreserving_orbitMap Coercive.axialRotationHolds_proof p).map_eq)
  have h3 : Integrable (fun w : (ℝ × ℝ) × (ℝ × Space) => S.indicator (fun z : ℝ × Space => ‖X z.1 z.2‖)
      (orbitMap w.1 w.2)) (boxMeasure.prod volume) :=
    (hS.integrable_comp h2.aestronglyMeasurable).2 h2
  exact integrable_swap_iff.1 h3

theorem aesm_orbit {X : ℝ → Space → Space}
    (hX : AEStronglyMeasurable (fun z : ℝ × Space => X z.1 z.2) volume) :
    AEStronglyMeasurable (fun w : (ℝ × Space) × (ℝ × ℝ) =>
      axialRot (-w.2.2) (X (w.1.1 + w.2.1) (axialRot w.2.2 w.1.2))) ((volume : Measure (ℝ × Space)).prod boxMeasure) := by
  have h1 : AEStronglyMeasurable (fun w : (ℝ × Space) × (ℝ × ℝ) => X (w.1.1 + w.2.1) (axialRot w.2.2 w.1.2))
      ((volume : Measure (ℝ × Space)).prod boxMeasure) :=
    hX.comp_quasiMeasurePreserving (Coercive.ModeL2Internal.quasiMeasurePreserving_shiftRot boxMeasure)
  have h2 : AEStronglyMeasurable (fun w : (ℝ × Space) × (ℝ × ℝ) => -w.2.2)
      ((volume : Measure (ℝ × Space)).prod boxMeasure) := (continuous_snd.snd.neg).aestronglyMeasurable
  have h3 : Continuous (Function.uncurry axialRot) := continuous_axialRot
  exact h3.comp_aestronglyMeasurable₂ h2 h1

theorem integrable_orbit_pair {X Y : ℝ → Space → Space} (hX : IsSquareField X)
    (hY : AEStronglyMeasurable (fun z : ℝ × Space => Y z.1 z.2) volume) {B R : ℝ}
    (hYb : ∀ σ y, ‖Y σ y‖ ≤ B) (hYR : ∀ σ y, R < ‖y‖ → Y σ y = 0) :
    Integrable (fun w : (ℝ × Space) × (ℝ × ℝ) =>
      inner ℝ (axialRot (-w.2.2) (X (w.1.1 + w.2.1) (axialRot w.2.2 w.1.2))) (Y w.1.1 w.1.2))
      (slab.prod boxMeasure) := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (hYb 0 0)
  have hI := ((integrable_orbit_norm hX R).mono_measure slab_prod_le).const_mul B
  have hYm : AEStronglyMeasurable (fun w : (ℝ × Space) × (ℝ × ℝ) => Y w.1.1 w.1.2)
      ((volume : Measure (ℝ × Space)).prod boxMeasure) :=
    hY.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
  have hm := ((aesm_orbit hX.1).inner (𝕜 := ℝ) hYm).mono_measure slab_prod_le
  refine hI.mono' hm ?_
  have a1 : ∀ᵐ w ∂(slab.prod boxMeasure), w.1.1 ∈ Set.Icc (0 : ℝ) 1 :=
    QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst slab_ae_mem
  have a2 : ∀ᵐ w ∂(slab.prod boxMeasure), w.2.1 ∈ Set.Ioc (0 : ℝ) 1 := by
    have b1 : ∀ᵐ p ∂boxMeasure, p.1 ∈ Set.Ioc (0 : ℝ) 1 :=
      QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst (ae_restrict_mem measurableSet_Ioc)
    exact QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd b1
  filter_upwards [a1, a2] with w h1 h2
  by_cases hw : R < ‖w.1.2‖
  · rw [hYR _ _ hw, inner_zero_right, norm_zero]
    exact mul_nonneg hB (Set.indicator_nonneg (fun _ _ => norm_nonneg _) _)
  · have hmem : orbitMap w.2 w.1 ∈ Set.Icc (-2 : ℝ) 3 ×ˢ Metric.closedBall (0 : Space) R := by
      show (w.1.1 + w.2.1, axialRot w.2.2 w.1.2) ∈ Set.Icc (-2 : ℝ) 3 ×ˢ Metric.closedBall (0 : Space) R
      refine Set.mk_mem_prod ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩ ?_
      rw [mem_closedBall_zero_iff, Coercive.norm_axialRot Coercive.axialRotationHolds_proof]
      exact not_lt.1 hw
    rw [Set.indicator_of_mem hmem]
    show _ ≤ B * ‖X (w.1.1 + w.2.1) (axialRot w.2.2 w.1.2)‖
    calc ‖inner ℝ (axialRot (-w.2.2) (X (w.1.1 + w.2.1) (axialRot w.2.2 w.1.2))) (Y w.1.1 w.1.2)‖
        ≤ ‖axialRot (-w.2.2) (X (w.1.1 + w.2.1) (axialRot w.2.2 w.1.2))‖ * ‖Y w.1.1 w.1.2‖ :=
          norm_inner_le_norm (𝕜 := ℝ) _ _
      _ = ‖X (w.1.1 + w.2.1) (axialRot w.2.2 w.1.2)‖ * ‖Y w.1.1 w.1.2‖ := by
          rw [Coercive.norm_axialRot Coercive.axialRotationHolds_proof]
      _ ≤ ‖X (w.1.1 + w.2.1) (axialRot w.2.2 w.1.2)‖ * B :=
          mul_le_mul_of_nonneg_left (hYb _ _) (norm_nonneg _)
      _ = B * ‖X (w.1.1 + w.2.1) (axialRot w.2.2 w.1.2)‖ := mul_comm _ _

theorem modeVel_pair_ae {X : ℝ → Space → Space} (hX : IsSquareField X) (Y : ℝ → Space → Space) (ι : ℤ × ℤ) :
    ∀ᵐ z : ℝ × Space, ∑ i : Fin 3, modeVel ι X z.1 z.2 i * ((Y z.1 z.2 i : ℝ) : ℂ) =
      (1 / (2 * Real.pi) : ℂ) * ∫ p, expFactor ι p.1 p.2 *
        ((inner ℝ (axialRot (-p.2) (X (z.1 + p.1) (axialRot p.2 z.2))) (Y z.1 z.2) : ℝ) : ℂ) ∂boxMeasure := by
  filter_upwards [ae_integrable_orbit Coercive.axialRotationHolds_proof (locallyIntegrable_of_square hX)] with z hz
  have hz' : Integrable (fun p : ℝ × ℝ => X (z.1 + p.1) (axialRot p.2 z.2)) boxMeasure := hz
  have hc : ∀ j : Fin 3, Integrable (fun p : ℝ × ℝ => expFactor ι p.1 p.2 *
      ((axialRot (-p.2) (X (z.1 + p.1) (axialRot p.2 z.2)) j : ℝ) : ℂ)) boxMeasure := by
    intro j
    have hj := integrable_velComponent Coercive.axialRotationHolds_proof hz' j
    refine hj.norm.mono' ((continuous_expFactor ι).aestronglyMeasurable.mul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hj.1)) ?_
    refine Filter.Eventually.of_forall fun p => ?_
    simp only [norm_mul, norm_expFactor, one_mul, Complex.norm_real, le_refl]
  have hm : ∀ j : Fin 3, modeVel ι X z.1 z.2 j = (1 / (2 * Real.pi) : ℂ) * ∫ p, expFactor ι p.1 p.2 *
      ((axialRot (-p.2) (X (z.1 + p.1) (axialRot p.2 z.2)) j : ℝ) : ℂ) ∂boxMeasure := by
    intro j
    show (1 / (2 * Real.pi) : ℂ) * ∫ τ in (0 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      expFactor ι τ φ * ((axialRot (-φ) (X (z.1 + τ) (axialRot φ z.2)) j : ℝ) : ℂ) = _
    rw [iter_eq_prod (fun τ φ => expFactor ι τ φ * ((axialRot (-φ) (X (z.1 + τ) (axialRot φ z.2)) j : ℝ) : ℂ))
      (hc j)]
  simp only [hm]
  have e1 : ∀ j : Fin 3, (1 / (2 * Real.pi) : ℂ) * (∫ p, expFactor ι p.1 p.2 *
      ((axialRot (-p.2) (X (z.1 + p.1) (axialRot p.2 z.2)) j : ℝ) : ℂ) ∂boxMeasure) * ((Y z.1 z.2 j : ℝ) : ℂ)
      = (1 / (2 * Real.pi) : ℂ) * ∫ p, expFactor ι p.1 p.2 *
      ((axialRot (-p.2) (X (z.1 + p.1) (axialRot p.2 z.2)) j : ℝ) : ℂ) * ((Y z.1 z.2 j : ℝ) : ℂ) ∂boxMeasure := by
    intro j
    rw [mul_assoc, integral_mul_const]
  simp only [e1, ← Finset.mul_sum]
  congr 1
  rw [← integral_finsetSum _ (fun j _ => (hc j).mul_const _)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem modePair_eq {X Y : ℝ → Space → Space} (hX : IsSquareField X)
    (hY : AEStronglyMeasurable (fun z : ℝ × Space => Y z.1 z.2) volume) {B R : ℝ}
    (hYb : ∀ σ y, ‖Y σ y‖ ≤ B) (hYR : ∀ σ y, R < ‖y‖ → Y σ y = 0) (ι : ℤ × ℤ) :
    Integrable (fun z : ℝ × Space => ∑ i : Fin 3, modeVel ι X z.1 z.2 i * ((Y z.1 z.2 i : ℝ) : ℂ)) slab ∧
    ∫ z, ∑ i : Fin 3, modeVel ι X z.1 z.2 i * ((Y z.1 z.2 i : ℝ) : ℂ) ∂slab =
      (1 / (2 * Real.pi) : ℂ) * ∫ p, expFactor ι p.1 p.2 *
        ((∫ σ in Set.Icc (0 : ℝ) 1, ∫ y, inner ℝ (axialRot (-p.2) (X (σ + p.1) (axialRot p.2 y))) (Y σ y) : ℝ) : ℂ)
        ∂boxMeasure := by
  set k : (ℝ × Space) × (ℝ × ℝ) → ℝ := fun w =>
    inner ℝ (axialRot (-w.2.2) (X (w.1.1 + w.2.1) (axialRot w.2.2 w.1.2))) (Y w.1.1 w.1.2) with hkdef
  have hk : Integrable k (slab.prod boxMeasure) := integrable_orbit_pair hX hY hYb hYR
  set K : (ℝ × Space) × (ℝ × ℝ) → ℂ := fun w => expFactor ι w.2.1 w.2.2 * ((k w : ℝ) : ℂ) with hKdef
  have hK : Integrable K (slab.prod boxMeasure) := by
    refine hk.norm.mono' (((continuous_expFactor ι).comp continuous_snd).aestronglyMeasurable.mul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hk.1)) ?_
    refine Filter.Eventually.of_forall fun w => ?_
    simp only [hKdef, norm_mul, norm_expFactor, one_mul, Complex.norm_real, le_refl]
  have hae : (fun z : ℝ × Space => ∑ i : Fin 3, modeVel ι X z.1 z.2 i * ((Y z.1 z.2 i : ℝ) : ℂ)) =ᵐ[slab]
      fun z => (1 / (2 * Real.pi) : ℂ) * ∫ p, K (z, p) ∂boxMeasure :=
    slab_ac.ae_le (modeVel_pair_ae hX Y ι)
  have hint : Integrable (fun z : ℝ × Space => ∫ p, K (z, p) ∂boxMeasure) slab := hK.integral_prod_left
  refine ⟨(hint.const_mul _).congr hae.symm, ?_⟩
  rw [integral_congr_ae hae, integral_const_mul]
  congr 1
  have hK' : Integrable (Function.uncurry fun (z : ℝ × Space) (p : ℝ × ℝ) => K (z, p)) (slab.prod boxMeasure) := hK
  rw [integral_integral_swap hK']
  refine integral_congr_ae ?_
  filter_upwards [hk.prod_left_ae] with p hp
  simp only [hKdef]
  rw [integral_const_mul, integral_complex_ofReal, integral_prod _ hp]

theorem inner_reVec (m : Fin 3 → ℂ) (Y : Space) :
    inner ℝ (Coercive.reVec m) Y = (∑ i : Fin 3, m i * ((Y i : ℝ) : ℂ)).re := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Coercive.reVec_apply, Complex.re_sum, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem inner_imVec (m : Fin 3 → ℂ) (Y : Space) :
    inner ℝ (Coercive.imVec m) Y = (∑ i : Fin 3, m i * ((Y i : ℝ) : ℂ)).im := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Coercive.imVec_apply, Complex.im_sum, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem exists_bound_periodic {Y : ℝ → Space → Space} (hc : Continuous (fun z : ℝ × Space => Y z.1 z.2))
    (hp : IsTimePeriodic Y) {R : ℝ} (hR : ∀ σ y, R < ‖y‖ → Y σ y = 0) : ∃ B, ∀ σ y, ‖Y σ y‖ ≤ B := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod (isCompact_closedBall (0 : Space) R)).exists_bound_of_continuousOn
    (f := fun z : ℝ × Space => Y z.1 z.2) hc.continuousOn
  refine ⟨max C 0, fun σ y => ?_⟩
  by_cases hy : R < ‖y‖
  · rw [hR σ y hy, norm_zero]
    exact le_max_right _ _
  · have hper : Function.Periodic (fun s => Y s y) 1 := fun s => hp s y
    have e : Y σ y = Y (Int.fract σ) y := by
      have h := Function.Periodic.sub_int_mul_eq hper (x := σ) ⌊σ⌋
      simp only [mul_one] at h
      rw [Int.fract, h]
    rw [e]
    refine (hC (Int.fract σ, y) (Set.mk_mem_prod ⟨Int.fract_nonneg σ, (Int.fract_lt_one σ).le⟩ ?_)).trans
      (le_max_left _ _)
    rw [mem_closedBall_zero_iff]
    exact not_lt.1 hy

theorem modeVel_periodic {X : ℝ → Space → Space} (hX : IsTimePeriodic X) (ι : ℤ × ℤ) :
    IsTimePeriodic (modeVel ι X) := by
  intro σ y
  have e : (fun (τ φ : ℝ) (i : Fin 3) => axialRot (-φ) (X (σ + 1 + τ) (axialRot φ y)) i) =
      fun τ φ i => axialRot (-φ) (X (σ + τ) (axialRot φ y)) i := by
    funext τ φ i
    rw [show σ + 1 + τ = σ + τ + 1 by ring, hX]
  show modeAverage ι (fun (τ φ : ℝ) (i : Fin 3) => axialRot (-φ) (X (σ + 1 + τ) (axialRot φ y)) i) =
    modeAverage ι (fun (τ φ : ℝ) (i : Fin 3) => axialRot (-φ) (X (σ + τ) (axialRot φ y)) i)
  rw [e]

theorem aesm_reVec_modeVel {Q : ℝ → Space → Space} (hQ : AEStronglyMeasurable (fun z : ℝ × Space => Q z.1 z.2) volume)
    (ι : ℤ × ℤ) : AEStronglyMeasurable (fun z : ℝ × Space => Coercive.reVec (modeVel ι Q z.1 z.2)) volume := by
  have h : ∀ i : Fin 3, AEStronglyMeasurable
      (fun z : ℝ × Space => (modeVel ι Q z.1 z.2 i).re • unitVector i) volume := fun i =>
    (Complex.continuous_re.comp_aestronglyMeasurable (aestronglyMeasurable_modeVel hQ ι i)).smul_const (unitVector i)
  unfold Coercive.reVec
  exact Finset.aestronglyMeasurable_sum Finset.univ fun i _ => h i

theorem aesm_imVec_modeVel {Q : ℝ → Space → Space} (hQ : AEStronglyMeasurable (fun z : ℝ × Space => Q z.1 z.2) volume)
    (ι : ℤ × ℤ) : AEStronglyMeasurable (fun z : ℝ × Space => Coercive.imVec (modeVel ι Q z.1 z.2)) volume := by
  have h : ∀ i : Fin 3, AEStronglyMeasurable
      (fun z : ℝ × Space => (modeVel ι Q z.1 z.2 i).im • unitVector i) volume := fun i =>
    (Complex.continuous_im.comp_aestronglyMeasurable (aestronglyMeasurable_modeVel hQ ι i)).smul_const (unitVector i)
  unfold Coercive.imVec
  exact Finset.aestronglyMeasurable_sum Finset.univ fun i _ => h i

theorem periodLIntegral_cnormSq_lt_top {Q : ℝ → Space → Space} (hQ : IsSquareField Q) (ι : ℤ × ℤ) :
    periodLIntegral (fun σ y => cnormSq (modeVel ι Q σ y)) < ⊤ := by
  have hm : AEStronglyMeasurable (fun z : ℝ × Space => cnormSq (modeVel ι Q z.1 z.2)) slab :=
    (aestronglyMeasurable_cnormSq (fun i => aestronglyMeasurable_modeVel hQ.1 ι i)).mono_ac slab_ac
  rw [periodLIntegral_eq_slab _ hm]
  exact lt_top_iff_ne_top.2 ((lintegral_ofReal_ne_top_iff_integrable hm
    (Filter.Eventually.of_forall fun z => cnorm_nonneg _)).2
    (integrable_cnormSq_modeVel CoerciveWeak.modeSquareSumHolds_closed hQ ι))

theorem re_pairing_eq {f : ℝ × Space → ℂ} (hf : Integrable f slab) :
    ∫ σ in Set.Icc (0 : ℝ) 1, ∫ y, (f (σ, y)).re = (∫ z, f z ∂slab).re := by
  rw [← integral_prod (fun z => (f z).re) hf.re]
  have h := integral_re hf
  simpa only [RCLike.re_to_complex] using h

theorem im_pairing_eq {f : ℝ × Space → ℂ} (hf : Integrable f slab) :
    ∫ σ in Set.Icc (0 : ℝ) 1, ∫ y, (f (σ, y)).im = (∫ z, f z ∂slab).im := by
  rw [← integral_prod (fun z => (f z).im) hf.im]
  have h := integral_im hf
  simpa only [RCLike.im_to_complex] using h

/-- If a mode of a field vanishes almost everywhere, the same mode of its solenoidal part vanishes
too. Here `F` is square integrable over a period with solenoidal part `Q`, and for every shift `τ`
and rotation `φ` the moved `Q` is the solenoidal part of the moved `F`. The proof writes the pairing
of the mode of `Q` with a test field or a gradient as an average of pairings of the moved `Q`
(`Breakdown.CertCell.Internal.ActuatorPairingGradient.modePair_eq`), which vanishes because the mode
of `F` vanishes and the moved `Q` is orthogonal to gradients, and concludes with the density
statement `Breakdown.Coercive.gradSolenoidalDensityHolds_proof` for the real and the imaginary part.
-/
theorem solenoidalPart_modeVel_ae_zero {F Q : ℝ → Space → Space} (hF : IsSquareField F) (hQ : Coercive.IsSolenoidalPartOf F Q)
    (hmove : ∀ τ φ, Coercive.IsSolenoidalPartOf (fun σ y => axialRot (-φ) (F (σ + τ) (axialRot φ y)))
      (fun σ y => axialRot (-φ) (Q (σ + τ) (axialRot φ y))))
    (ι : ℤ × ℤ) (hFι : ∀ᵐ z : ℝ × Space, modeVel ι F z.1 z.2 = 0) :
    ∀ᵐ z : ℝ × Space, modeVel ι Q z.1 z.2 = 0 := by
  have hQs : IsSquareField Q := Coercive.PairingSplitInternal.square_of_solenoidal hQ
  have kt : ∀ ψ, IsPeriodicTestField ψ →
      Integrable (fun z : ℝ × Space => ∑ i : Fin 3, modeVel ι Q z.1 z.2 i * ((ψ z.1 z.2 i : ℝ) : ℂ)) slab ∧
      ∫ z, ∑ i : Fin 3, modeVel ι Q z.1 z.2 i * ((ψ z.1 z.2 i : ℝ) : ℂ) ∂slab = 0 := by
    intro ψ hψ
    obtain ⟨R, hR⟩ := hψ.2.2.1
    have hc : Continuous (fun z : ℝ × Space => ψ z.1 z.2) := hψ.1.continuous
    obtain ⟨B, hB⟩ := exists_bound_periodic hc hψ.2.1 hR
    have pQ := modePair_eq hQs hc.aestronglyMeasurable hB hR ι
    have pF := modePair_eq hF hc.aestronglyMeasurable hB hR ι
    refine ⟨pQ.1, ?_⟩
    rw [pQ.2]
    have e : ∀ p : ℝ × ℝ,
        (∫ σ in Set.Icc (0 : ℝ) 1, ∫ y, inner ℝ (axialRot (-p.2) (Q (σ + p.1) (axialRot p.2 y))) (ψ σ y))
        = ∫ σ in Set.Icc (0 : ℝ) 1, ∫ y, inner ℝ (axialRot (-p.2) (F (σ + p.1) (axialRot p.2 y))) (ψ σ y) :=
      fun p => (hmove p.1 p.2).2.2.2.2 ψ hψ
    simp only [e]
    rw [← pF.2]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [slab_ac.ae_le hFι] with z hz
    simp [hz]
  have kg : ∀ q, IsPeriodicTestPotential q →
      Integrable (fun z : ℝ × Space => ∑ i : Fin 3, modeVel ι Q z.1 z.2 i *
        ((gradientAt (q z.1) z.2 i : ℝ) : ℂ)) slab ∧
      ∫ z, ∑ i : Fin 3, modeVel ι Q z.1 z.2 i * ((gradientAt (q z.1) z.2 i : ℝ) : ℂ) ∂slab = 0 := by
    intro q hq
    obtain ⟨R, hR⟩ := hq.2.2
    have hc : Continuous (fun z : ℝ × Space => gradientAt (q z.1) z.2) :=
      Coercive.Internal.SolenoidalPart.continuous_gradOf hq.1
    have hp : IsTimePeriodic (fun σ y => gradientAt (q σ) y) := fun σ y => by
      have e : q (σ + 1) = q σ := funext (hq.2.1 σ)
      simp only [e]
    obtain ⟨B, hB⟩ := exists_bound_periodic hc hp (Coercive.Internal.SolenoidalPart.gradOf_zero hR)
    have pQ := modePair_eq hQs hc.aestronglyMeasurable hB (Coercive.Internal.SolenoidalPart.gradOf_zero hR) ι
    refine ⟨pQ.1, ?_⟩
    rw [pQ.2]
    have e : ∀ p : ℝ × ℝ,
        (∫ σ in Set.Icc (0 : ℝ) 1, ∫ y, inner ℝ (axialRot (-p.2) (Q (σ + p.1) (axialRot p.2 y)))
          (gradientAt (q σ) y)) = 0 :=
      fun p => (hmove p.1 p.2).2.2.2.1 q hq
    simp only [e, Complex.ofReal_zero, mul_zero, integral_zero]
  have hre : ∀ᵐ z : ℝ × Space, Coercive.reVec (modeVel ι Q z.1 z.2) = 0 := by
    refine Coercive.gradSolenoidalDensityHolds_proof (fun σ y => Coercive.reVec (modeVel ι Q σ y))
      (aesm_reVec_modeVel hQs.1 ι) (fun σ y => by simp only [modeVel_periodic hQs.2.1 ι σ y]) ?_ ?_ ?_
    · exact lt_of_le_of_lt (periodLIntegral_mono fun σ y => Coercive.reVec_le _)
        (periodLIntegral_cnormSq_lt_top hQs ι)
    · intro q hq
      obtain ⟨hi, h0⟩ := kg q hq
      simp only [inner_reVec]
      rw [re_pairing_eq hi, h0, Complex.zero_re]
    · intro ψ hψ
      obtain ⟨hi, h0⟩ := kt ψ hψ
      simp only [inner_reVec]
      rw [re_pairing_eq hi, h0, Complex.zero_re]
  have him : ∀ᵐ z : ℝ × Space, Coercive.imVec (modeVel ι Q z.1 z.2) = 0 := by
    refine Coercive.gradSolenoidalDensityHolds_proof (fun σ y => Coercive.imVec (modeVel ι Q σ y))
      (aesm_imVec_modeVel hQs.1 ι) (fun σ y => by simp only [modeVel_periodic hQs.2.1 ι σ y]) ?_ ?_ ?_
    · exact lt_of_le_of_lt (periodLIntegral_mono fun σ y => Coercive.imVec_le _)
        (periodLIntegral_cnormSq_lt_top hQs ι)
    · intro q hq
      obtain ⟨hi, h0⟩ := kg q hq
      simp only [inner_imVec]
      rw [im_pairing_eq hi, h0, Complex.zero_im]
    · intro ψ hψ
      obtain ⟨hi, h0⟩ := kt ψ hψ
      simp only [inner_imVec]
      rw [im_pairing_eq hi, h0, Complex.zero_im]
  filter_upwards [hre, him] with z h1 h2
  funext i
  apply Complex.ext
  · have := congrArg (fun v : Space => v i) h1
    simpa [Coercive.reVec_apply] using this
  · have := congrArg (fun v : Space => v i) h2
    simpa [Coercive.imVec_apply] using this

end Internal.ActuatorPairingGradient

end CertCell

end Breakdown
