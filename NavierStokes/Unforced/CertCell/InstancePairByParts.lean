/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.InstancePairByPartsMollify
public import NavierStokes.Unforced.CertCell.InstancePairByPartsModes

/-!
# The pairing of an actuator with the multiplier is the pairing of the two gradients

For each actuator `b`, the cell layer wants the number `multiplierRight` as the pairing
`∫₀¹ ∫ ⟨∇V, ∇b⟩` of two gradients, computed mode by mode. The main result is
`Breakdown.CertCell.InstancePair.actuatorPairingByParts`: `ActuatorGradientModes` implies
`ActuatorPairingByParts`, this identity for an actuator instance, actuators of the prescribed shape
and a perturbation `(v, G, H, g)`. `NavierStokes.Unforced.CertCell.InstancePairSurrogateClosed` uses
it.

## Motivation

The rest inequality of the coercive theorem contains, for each actuator `b`, the number
`multiplierRight`: the pairing of `b` with `-ΔV` plus sums over the modes weighted by the
piece weights, for a perturbation with velocity `V`. The cell layer wants this number as
`∫₀¹ ∫ ⟨∇V, ∇b⟩`, which can be computed mode by mode on the cells. The module proves the
proposition `ActuatorPairingByParts`. It serves the pair surrogate of the cell layer
(question `unforced`).

## The idea

The first term of `multiplierRight` is `∫₀¹ ∫ ⟨-tr H, b⟩`, with `H` the weak second
derivative of the perturbation. At almost every time the gradient `G`, `tr H` and `∇b` are
square integrable in space, `b` is bounded with bounded support, and integration by parts
gives `∫ ⟨-tr H, b⟩ = ∫ ⟨G, ∇b⟩`. The mode sums vanish term by term. If a harmonic `ι` is,
up to sign, the harmonic of a label of the actuator, the instance says that `ι` is in no
mode set of the weights, so the sign factors `sgn` are zero. For every other harmonic the
mode of `b` and the mode of `∇b` are zero almost everywhere.

## Main results

* **all** `Breakdown.CertCell.InstancePair.actuatorPairingByParts`: `ActuatorGradientModes`
  implies `ActuatorPairingByParts`. The conclusion: for an actuator instance
  (`IsActuatorInstance`), actuators of the prescribed shape (`ActuatorShapeFacts`), a
  parameter `q` of the certificate and a perturbation `(v, G, H, g)` of period
  `D.cert.period q`, `multiplierRight (D.pieces q) v G H (D.cert.actuator i)` equals
  `∫₀¹ ∫ matInner (G σ y) (gradField (D.cert.actuator i) σ y) dy dσ`.
* **general lemma** `Breakdown.CertCell.InstancePair.Internal.ByParts.slice_lintegral_finite`: if
  the integral over a period of a measurable function is finite, then its integral in space is
  finite at almost every time of `[0, 1]`.

There are 2 further lemmas, on harmonics that are in no mode set of a piece.

## Relations

The module uses `trace_pairing_by_parts` of
`NavierStokes.Unforced.CertCell.InstancePairByPartsMollify` and
`modeGrad_gradField_ae_zero` of `NavierStokes.Unforced.CertCell.InstancePairByPartsModes`.
The propositions are defined in `NavierStokes.Unforced.CertCell.InstancePairStatements`. The
theorem is used in `NavierStokes.Unforced.CertCell.InstancePairSurrogateClosed`.

## What stays open

`ActuatorGradientModes` is a hypothesis; `NavierStokes.Unforced.CertCell.InstancePairGradModes`
proves it. The identity is for a given perturbation; the instance and the shape of the
actuators are hypotheses that a cell system supplies.
-/

@[expose] public section

open scoped ENNReal
open MeasureTheory Filter

noncomputable section

namespace Breakdown

namespace CertCell

namespace InstancePair

open Instance

namespace Internal.ByParts

/-- If the integral over a period of a measurable function is finite, then its integral in space is
finite at almost every time of `[0, 1]`. -/
theorem slice_lintegral_finite {F : ℝ → Space → ℝ}
    (hm : AEStronglyMeasurable (fun z : ℝ × Space => F z.1 z.2) volume) (h : periodLIntegral F < ⊤) :
    ∀ᵐ σ, σ ∈ Set.Icc (0 : ℝ) 1 → ∫⁻ y, ENNReal.ofReal (F σ y) < ⊤ := by
  have hm' : AEMeasurable (fun z : ℝ × Space => ENNReal.ofReal (F z.1 z.2))
      ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod volume) := by
    have e : (volume.restrict (Set.Icc (0 : ℝ) 1)).prod (volume : Measure Space) =
        (volume : Measure (ℝ × Space)).restrict (Set.Icc 0 1 ×ˢ Set.univ) := by
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
    rw [e]
    exact hm.aemeasurable.ennreal_ofReal.restrict
  have h2 := ae_lt_top' hm'.lintegral_prod_right' h.ne
  exact (ae_restrict_iff' measurableSet_Icc).1 h2

theorem sgn_eq_zero_of_not_inPiece {T : Set (ℤ × ℤ)} {ι : ℤ × ℤ} (h : ¬ PieceWeights.inPiece T ι) :
    PieceWeights.sgn T ι = 0 := by
  unfold PieceWeights.inPiece at h
  push Not at h
  simp [PieceWeights.sgn, h.1, h.2]

theorem not_inPiece_of_label {T : Set (ℤ × ℤ)} {m : ℕ} {ι ι' : ℤ × ℤ}
    (hn : ¬ PieceWeights.inPiece T (labelHarmonic m ι')) (he : labelHarmonic m ι' = ι ∨ labelHarmonic m ι' = -ι) :
    ¬ PieceWeights.inPiece T ι := by
  unfold PieceWeights.inPiece at hn ⊢
  rcases he with h | h
  · rwa [h] at hn
  · rw [h, neg_neg] at hn
    exact fun h' => hn h'.symm

end Internal.ByParts

open Internal.ByParts in
/-- If `ActuatorGradientModes` holds, `multiplierRight` of an actuator is the pairing of the two
gradients over a period. The conclusion is `ActuatorPairingByParts`: for `IsActuatorInstance`,
actuators with `ActuatorShapeFacts`, a parameter `q` of the certificate and a perturbation,
`multiplierRight (D.pieces q) v G H (D.cert.actuator i)` is the integral over a period of
`matInner (G σ y) (gradField (D.cert.actuator i) σ y)`. The proof integrates the first term by parts
at almost every time
(`Breakdown.CertCell.InstancePair.Internal.ByPartsMollify.trace_pairing_by_parts`), and the mode
terms vanish: the sign factors are zero on the harmonics, up to sign, of the labels of the actuator,
and elsewhere the modes of the actuator and of its gradient vanish almost everywhere. -/
theorem actuatorPairingByParts (hgm : ActuatorGradientModes) : ActuatorPairingByParts := by
  intro k C nE nM D S jmax hinst hfmt q hq v G H g hp i
  unfold multiplierRight
  rw [← add_zero (∫ σ in Set.Icc (0 : ℝ) 1, ∫ y, matInner (G σ y) (gradField (D.cert.actuator i) σ y))]
  congr 1
  · refine setIntegral_congr_ae measurableSet_Icc ?_
    have hG := slice_lintegral_finite (F := fun σ y => matSq (G σ y))
      (continuous_entrySq.comp_aestronglyMeasurable hp.measurable_gradient)
      hp.gradient_finite
    have hH := slice_lintegral_finite (F := fun σ y => ‖secondDerivTrace (H σ y)‖ ^ 2)
      ((continuous_secondDerivTrace.comp_aestronglyMeasurable
        hp.measurable_secondDeriv).norm.pow 2) hp.sumSecondPartials_finite
    have hD := slice_lintegral_finite (F := fun σ y => matSq (gradField (D.cert.actuator i) σ y))
      (continuous_entrySq.comp_aestronglyMeasurable (hfmt i).gradient_measurable)
      (hfmt i).gradient_finite
    obtain ⟨Bb, Rb, hbd⟩ := (hfmt i).bounded_support
    filter_upwards [hG, hH, hD, hp.weak_secondDeriv] with σ h1 h2 h3 h4 hσ
    exact Internal.ByPartsMollify.trace_pairing_by_parts ((hfmt i).weak_gradient σ) (fun y => (hbd σ y).1)
      (fun y => (hbd σ y).2) (h3 hσ) h4 (h1 hσ) (h2 hσ)
  · refine (tsum_congr fun ι => ?_).trans tsum_zero
    refine integral_eq_zero_of_ae (Eventually.of_forall fun σ => ?_)
    refine integral_eq_zero_of_ae ?_
    by_cases hι : ∃ ι' ∈ S i, labelHarmonic D.azimuthOrder ι' = ι ∨ labelHarmonic D.azimuthOrder ι' = -ι
    · obtain ⟨ι', hι', he⟩ := hι
      have hb := hinst.modes_bound i ι' hι'
      have hsE : ∀ β, PieceWeights.sgn ((D.pieces q).epsP β).modes ι = 0 := fun β =>
        sgn_eq_zero_of_not_inPiece (not_inPiece_of_label (hinst.eps_avoid q hq β ι' hb.1 hb.2) he)
      have hsM : ∀ β, PieceWeights.sgn ((D.pieces q).muP β).modes ι = 0 := fun β =>
        sgn_eq_zero_of_not_inPiece (not_inPiece_of_label (hinst.mu_avoid q hq β ι' hb.1 hb.2) he)
      filter_upwards with y
      simp [hsE, hsM]
    · push Not at hι
      have hg0 := Internal.ByPartsModes.modeGrad_gradField_ae_zero hgm hinst.azimuth_pos (hfmt i) hι σ
      filter_upwards [hg0, FracInternal.RowTurnPair.axis_null] with y hy hax
      have hv : modeVel ι (D.cert.actuator i) σ y = 0 := by
        by_contra h
        obtain ⟨ι', hι', he⟩ := (hfmt i).modes_in ι σ y hax h
        rcases he with h' | h'
        · exact (hι ι' hι').1 h'
        · exact (hι ι' hι').2 h'
      rw [hy, hv]
      simp [curlOfGrad, cdot]

end InstancePair

end CertCell

end Breakdown
