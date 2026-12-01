/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.BridgeStatements
public import NavierStokes.Unforced.Cert.CoerciveModeL2

/-!
# The integral over space equals the integral of the average over rotations

To pass from an integral over space to an integral over the half plane, a density is first replaced
by its average over all rotations about the axis. `Breakdown.CertCell.Bridge.rotationAverage` shows
that this does not change the integral: for every almost everywhere measurable `f : ℝ³ → [0, ∞]`,
`∫ f(y) dy = ∫ (1/2π) ∫₀^{2π} f (R_φ y) dφ dy`, where `R_φ` is the rotation `axialRot φ`. The proof
uses that each rotation preserves the volume,
`Breakdown.CertCell.Bridge.RotationAverageInternal.measurePreserving_axialRot`, and Tonelli's
theorem. `NavierStokes.Unforced.CertCell.CellLayerJunctions` uses the result.

## Motivation

To pass from an integral over space to an integral over the half plane, a density is first
replaced by its average over all rotations about the axis. This module proves that the
replacement does not change the integral. It serves the passage from space-time integrals
to forms on the half plane in the cell layer (question `unforced`).

## The idea

The rotation `R_φ` about the axis is a linear isometry of `ℝ³`, so it preserves Lebesgue
measure. Hence `∫ f (R_φ y) dy = ∫ f(y) dy` for every `φ` and every measurable `f ≥ 0`.
Integrating over `φ ∈ [0, 2π]` with the factor `1/2π` and exchanging the two integrals by
Tonelli's theorem gives the statement. The exchange needs joint measurability of
`(y, φ) ↦ f (R_φ y)`, which follows because the map `(y, φ) ↦ R_φ y` sends null sets to null
sets backwards.

## Main results

* **general lemma** `Breakdown.CertCell.Bridge.rotationAverage`: the proposition
  `RotationAverageHolds`: for every almost everywhere measurable `f : ℝ³ → [0, ∞]`,
  `∫ f(y) dy = ∫ (1/2π) ∫₀^{2π} f (R_φ y) dφ dy`.
* **general lemma** `Breakdown.CertCell.Bridge.RotationAverageInternal.measurePreserving_axialRot`:
  each rotation about the axis preserves the volume of `ℝ³`.
* **general lemma**
  `Breakdown.CertCell.Bridge.RotationAverageInternal.measurableEmbedding_axialRot`: each rotation is
  a measurable embedding.
* **lemma**
  `Breakdown.CertCell.Bridge.RotationAverageInternal.quasiMeasurePreserving_axialRot_pair`:
  for an s-finite measure `ν` on the angles, the map `(y, φ) ↦ R_φ y` is quasi measure
  preserving from the product measure to the volume.

## Relations

The statement is defined in `NavierStokes.Unforced.CertCell.BridgeStatements`; the module
also imports `NavierStokes.Unforced.Cert.CoerciveModeL2`. The end theorem is used in
`NavierStokes.Unforced.CertCell.CellLayerJunctions`, and the invariance of the volume in
`NavierStokes.Unforced.CertCell.InstanceLinkActuators`.

## What stays open

Nothing: the lemmas are proved in full generality as stated. They do not mention the
equations.
-/

@[expose] public section

open scoped ENNReal
open MeasureTheory

noncomputable section

namespace Breakdown

namespace CertCell

namespace Bridge

namespace RotationAverageInternal

/-- Each rotation about the axis preserves the volume of `ℝ³`. -/
theorem measurePreserving_axialRot (φ : ℝ) :
    MeasurePreserving (axialRot φ) (volume : Measure Space) volume := by
  obtain ⟨R, hR⟩ := Coercive.axialRotationHolds_proof.1 φ
  have h : axialRot φ = R := funext fun y => (hR y).symm
  rw [h]
  exact R.measurePreserving

/-- Each rotation `axialRot φ` about the axis is a measurable embedding of `ℝ³`. -/
theorem measurableEmbedding_axialRot (φ : ℝ) : MeasurableEmbedding (axialRot φ) := by
  obtain ⟨R, hR⟩ := Coercive.axialRotationHolds_proof.1 φ
  have h : axialRot φ = R := funext fun y => (hR y).symm
  rw [h]
  exact R.toHomeomorph.measurableEmbedding

/-- For an s-finite measure `ν` on the angles, the map `(y, φ) ↦ axialRot φ y` is quasi measure
preserving from the product of the volume and `ν` to the volume. -/
theorem quasiMeasurePreserving_axialRot_pair (ν : Measure ℝ) [SFinite ν] :
    QuasiMeasurePreserving (fun p : Space × ℝ => axialRot p.2 p.1)
      ((volume : Measure Space).prod ν) volume := by
  have hc : Continuous (fun p : Space × ℝ => axialRot p.2 p.1) := by
    have h := continuous_axialRot.comp
      ((continuous_snd : Continuous (fun p : Space × ℝ => p.2)).prodMk continuous_fst)
    exact h
  refine ⟨hc.measurable.aemeasurable, ?_⟩
  refine Measure.AbsolutelyContinuous.mk fun N hN h0 => ?_
  rw [Measure.map_apply hc.measurable hN, Measure.prod_apply_symm (hc.measurable hN)]
  have hz : ∀ φ : ℝ, (volume : Measure Space)
      ((fun y => (y, φ)) ⁻¹' ((fun p : Space × ℝ => axialRot p.2 p.1) ⁻¹' N)) = 0 := fun φ => by
    change (volume : Measure Space) (axialRot φ ⁻¹' N) = 0
    rw [(measurePreserving_axialRot φ).measure_preimage hN.nullMeasurableSet, h0]
  simp [hz]

end RotationAverageInternal

open RotationAverageInternal in
/-- The proposition `RotationAverageHolds`: for every almost everywhere measurable
`f : ℝ³ → [0, ∞]`, `∫ f(y) dy = ∫ (1/2π) ∫₀^{2π} f (axialRot φ y) dφ dy`. -/
theorem rotationAverage : RotationAverageHolds := by
  intro f hf
  have hpair : AEMeasurable (Function.uncurry fun (y : Space) (φ : ℝ) => f (axialRot φ y))
      ((volume : Measure Space).prod (volume.restrict (Set.Icc (0 : ℝ) (2 * Real.pi)))) :=
    hf.comp_quasiMeasurePreserving (quasiMeasurePreserving_axialRot_pair _)
  have hinner : ∀ φ : ℝ, ∫⁻ y, f (axialRot φ y) = ∫⁻ y, f y := fun φ =>
    (measurePreserving_axialRot φ).lintegral_comp_emb (measurableEmbedding_axialRot φ) f
  have hpi : ENNReal.ofReal (1 / (2 * Real.pi)) * ENNReal.ofReal (2 * Real.pi) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    have : 1 / (2 * Real.pi) * (2 * Real.pi) = 1 := by
      field_simp
    rw [this, ENNReal.ofReal_one]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_lintegral_swap hpair]
  simp only [hinner, lintegral_const, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
    Real.volume_Icc, sub_zero]
  rw [mul_comm (∫⁻ y, f y), ← mul_assoc, hpi, one_mul]

end Bridge

end CertCell

end Breakdown
