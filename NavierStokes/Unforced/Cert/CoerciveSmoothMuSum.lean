/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Cert.CoerciveSmoothMuMeasure

/-!
# The pairings of the velocity modes are summable over the modes

## Motivation

The velocity pairing `muPairing` is a sum over all modes of integrals. Does the sum converge?
This module proves that the terms are summable for a smooth perturbation and the
divergence-free part of a square integrable field. It serves the coercive theorems (chains
coercive and cell; question `unforced`).

## The idea

A perturbation `v` need not be square integrable, but `v/(1 + |y|)` is (`weighted v`). The
factor `1/(1 + |y|)` is invariant under the rotations about the axis, so the mode of
`weighted v` is the mode of `v` divided by `1 + |y|`. The weight `μ` decays like `|y|⁻²`, so
`|Re(i μ v_ι · conj Q_ι)| ≤ 2B |v_ι|²/(1 + |y|)² + B |Q_ι|²`. By the identity of Parseval for
the modes (`ModeSquareSumHolds`), the sums over `ι` of the integrals of `|v_ι|²/(1 + |y|)²` and
of `|Q_ι|²` are finite. So the pairings are absolutely summable.

## Main results

* **all** `Breakdown.Coercive.Internal.MuSmooth.pair_summable_of`: assume `ModeSquareSumHolds`.
  For admissible mode weights `m`, a smooth perturbation `v` and a divergence-free part `Q` of
  a field `F`, the family `ι ↦ pairMode m v Q ι` is summable.
* **all** `Breakdown.Coercive.Internal.MuSmooth.pairTerm_le`: if `|μ| ≤ B` and `|y|² |μ| ≤ B`
  for the weights `muW`, then `|pairTerm m v Q ι σ y|` is at most `2B` times the squared
  amplitude of the mode of `weighted v` plus `B` times that of the mode of `Q`.
* **all** `Breakdown.Coercive.Internal.MuSmooth.weighted_square`,
  `Breakdown.Coercive.Internal.MuSmooth.weighted_continuous`,
  `Breakdown.Coercive.Internal.MuSmooth.weighted_periodic`: `weighted v` is square integrable
  over a period for a smooth perturbation `v`, continuous if `v` is, and time periodic if `v` is.
* **general lemma** `Breakdown.Coercive.Internal.MuSmooth.tsum_mode_lt_top`: under
  `ModeSquareSumHolds`, `Σ_ι ∫∫ |X_ι|² < ∞` for a measurable, time periodic `X` that is square
  integrable over a period.

The module has no further public declarations.

## Relations

The module imports `NavierStokes.Unforced.Cert.CoerciveSmoothMuMeasure`.
`Breakdown.Coercive.modeMuEstimateSmoothHolds_of` uses the summability as a hypothesis of
`Breakdown.Coercive.Internal.MuSmooth.split_of_modes`. The field `weighted v` and its lemmas
are used by `NavierStokes.Unforced.Cert.CoerciveSmoothMuDecay`,
`NavierStokes.Unforced.Cert.CoerciveSmoothMuRest`,
`NavierStokes.Unforced.Cert.CoerciveSmoothMuSplit` and
`NavierStokes.Unforced.Cert.CoerciveSmoothMuTransport`.

The module uses the shared lemma `Breakdown.axialRot_smul` of
`NavierStokes.Unforced.Cert.CoerciveStatementLemmas`.

The module uses the shared lemmas `Breakdown.scaledField` of `NavierStokes.Unforced.Space.Coord`.

The module uses the shared lemmas `Breakdown.modeVel_scaledField` and
`Breakdown.cnormSq_modeVel_scaledField` of `NavierStokes.Unforced.Cert.CoerciveStatementLemmas`.

## What stays open

The summability is conditional on `Breakdown.Coercive.ModeSquareSumHolds`, which
`Breakdown.Coercive.modeSquareSumHolds_proved` proves.
-/

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory

noncomputable section

namespace Breakdown

namespace Coercive

namespace Internal.MuSmooth

theorem pairTerm_le {C : Type} (m : ModeWeights C) {B : ℝ}
    (hB : ∀ c y, |m.muW c y| ≤ B ∧ ‖y‖ ^ 2 * |m.muW c y| ≤ B ∧ ‖y‖ * ‖fderiv ℝ (m.muW c) y‖ ≤ B)
    (v Q : ℝ → Space → Space) (ι : ℤ × ℤ) (σ : ℝ) (y : Space) :
    |termMu m v Q ι σ y| ≤ 2 * B * cnormSq (modeVel ι (scaledField v) σ y) + B * cnormSq (modeVel ι Q σ y) := by
  obtain ⟨h1, h2, -⟩ := hB (m.classOf ι) y
  have hw := ModeL2Internal.abs_re_weighted_le (m.muW (m.classOf ι) y) (modeVel ι v σ y) (modeVel ι Q σ y)
    (t := 1) one_pos
  rw [cnormSq_modeVel_scaledField]
  have hx := cnorm_nonneg (modeVel ι v σ y)
  have hz := cnorm_nonneg (modeVel ι Q σ y)
  have hp : 0 < (1 + ‖y‖) ^ 2 := by positivity
  have hsq : (1 + ‖y‖) ^ 2 ≤ 2 * (1 + ‖y‖ ^ 2) := by nlinarith [sq_nonneg (‖y‖ - 1)]
  have hmu : |m.muW (m.classOf ι) y| * (1 + ‖y‖) ^ 2 ≤ 4 * B := by
    nlinarith [abs_nonneg (m.muW (m.classOf ι) y)]
  have e1 : |m.muW (m.classOf ι) y| * cnormSq (modeVel ι v σ y)
      ≤ 4 * B * (cnormSq (modeVel ι v σ y) / (1 + ‖y‖) ^ 2) := by
    rw [mul_div_assoc', le_div_iff₀ hp]
    nlinarith
  unfold termMu
  simp only [one_mul, div_one] at hw
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) h1
  have hexp : |m.muW (m.classOf ι) y| * ((cnormSq (modeVel ι v σ y) + cnormSq (modeVel ι Q σ y)) / 2)
      = |m.muW (m.classOf ι) y| * cnormSq (modeVel ι v σ y) / 2
        + |m.muW (m.classOf ι) y| * cnormSq (modeVel ι Q σ y) / 2 := by ring
  have hq := mul_le_mul_of_nonneg_right h1 hz
  have hbz := mul_nonneg hB0 hz
  linarith

theorem weighted_square (P : ℝ) (v : ℝ → Space → Space) (hv : IsSmoothPerturbation P v) :
    periodLIntegral (fun σ y => ‖scaledField v σ y‖ ^ 2) < ⊤ := by
  have h : (fun σ y => ‖scaledField v σ y‖ ^ 2) = fun σ y => ‖v σ y‖ ^ 2 / (1 + ‖y‖) ^ 2 := by
    funext σ y
    unfold scaledField
    have hp : 0 < 1 + ‖y‖ := by positivity
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hp), mul_pow, inv_pow]
    field_simp
  rw [h]
  exact hv.weighted_finite

theorem weighted_continuous (v : ℝ → Space → Space) (hv : Continuous (fun z : ℝ × Space => v z.1 z.2)) :
    Continuous (fun z : ℝ × Space => scaledField v z.1 z.2) := by
  unfold scaledField
  have hp : ∀ z : ℝ × Space, 1 + ‖z.2‖ ≠ 0 := fun z => by positivity
  exact ((continuous_const.add (continuous_norm.comp continuous_snd)).inv₀ hp).smul hv

theorem weighted_periodic (v : ℝ → Space → Space) (hv : IsTimePeriodic v) : IsTimePeriodic (scaledField v) := by
  intro σ y
  unfold scaledField
  rw [hv σ y]

theorem tsum_mode_lt_top (hPars : ModeSquareSumHolds) (X : ℝ → Space → Space)
    (hm : AEStronglyMeasurable (fun z : ℝ × Space => X z.1 z.2) volume) (hp : IsTimePeriodic X)
    (hs : periodLIntegral (fun σ y => ‖X σ y‖ ^ 2) < ⊤) :
    ∑' ι : ℤ × ℤ, ∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ENNReal.ofReal (cnormSq (modeVel ι X σ y)) < ⊤ := by
  rw [← hPars.1 X hm hp hs]
  exact hs

theorem pair_summable_of (hPars : ModeSquareSumHolds) {C : Type} (m : ModeWeights C) (P : ℝ) (b : FlowBounds C)
    (w : Space → ℝ) {w₀ epsSup epsGradSup ratio : ℝ}
    (hm : m.IsAdmissible P b w w₀ epsSup epsGradSup ratio)
    (v : ℝ → Space → Space) (hv : IsSmoothPerturbation P v) (F Q : ℝ → Space → Space)
    (hQ : IsSolenoidalPartOf F Q) :
    Summable (fun ι => pairMode m v Q ι) := by
  obtain ⟨B, hB⟩ := hm.muW_decay
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB (m.classOf 0) 0).1
  have hvc : Continuous (fun z : ℝ × Space => v z.1 z.2) := hv.smooth.continuous
  have hA := tsum_mode_lt_top hPars (scaledField v) (weighted_continuous v hvc).aestronglyMeasurable
    (weighted_periodic v hv.periodic) (weighted_square P v hv)
  have hZ := tsum_mode_lt_top hPars Q hQ.1 hQ.2.1 hQ.2.2.1
  have hcw : ∀ ι, Measurable (fun z : ℝ × Space => ENNReal.ofReal (cnormSq (modeVel ι (scaledField v) z.1 z.2))) :=
    fun ι => (continuous_cnormSq_modeVel (weighted_continuous v hvc) ι).measurable.ennreal_ofReal
  set L : ℤ × ℤ → ℝ≥0∞ := fun ι =>
    ∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ENNReal.ofReal |termMu m v Q ι σ y| with hL
  have hLle : ∀ ι, L ι ≤ ENNReal.ofReal (2 * B) *
      (∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ENNReal.ofReal (cnormSq (modeVel ι (scaledField v) σ y)))
      + ENNReal.ofReal B * ∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ENNReal.ofReal (cnormSq (modeVel ι Q σ y)) := by
    intro ι
    have hpt : ∀ σ y, ENNReal.ofReal |termMu m v Q ι σ y|
        ≤ ENNReal.ofReal (2 * B) * ENNReal.ofReal (cnormSq (modeVel ι (scaledField v) σ y))
          + ENNReal.ofReal B * ENNReal.ofReal (cnormSq (modeVel ι Q σ y)) := fun σ y => by
      rw [← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul hB0,
        ← ENNReal.ofReal_add (mul_nonneg (by linarith) (cnorm_nonneg _)) (mul_nonneg hB0 (cnorm_nonneg _))]
      exact ENNReal.ofReal_le_ofReal (pairTerm_le m hB v Q ι σ y)
    calc L ι ≤ ∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y,
          (ENNReal.ofReal (2 * B) * ENNReal.ofReal (cnormSq (modeVel ι (scaledField v) σ y))
            + ENNReal.ofReal B * ENNReal.ofReal (cnormSq (modeVel ι Q σ y))) :=
          lintegral_mono fun σ => lintegral_mono fun y => hpt σ y
      _ = _ := by
          have hin : ∀ σ, ∫⁻ y, (ENNReal.ofReal (2 * B) * ENNReal.ofReal (cnormSq (modeVel ι (scaledField v) σ y))
              + ENNReal.ofReal B * ENNReal.ofReal (cnormSq (modeVel ι Q σ y)))
              = ENNReal.ofReal (2 * B) * (∫⁻ y, ENNReal.ofReal (cnormSq (modeVel ι (scaledField v) σ y)))
                + ENNReal.ofReal B * ∫⁻ y, ENNReal.ofReal (cnormSq (modeVel ι Q σ y)) := fun σ => by
            have hmσ : Measurable (fun y => ENNReal.ofReal (2 * B)
                * ENNReal.ofReal (cnormSq (modeVel ι (scaledField v) σ y))) :=
              ((hcw ι).comp measurable_prodMk_left).const_mul _
            rw [lintegral_add_left hmσ,
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          simp_rw [hin]
          have hmo : Measurable (fun σ => ENNReal.ofReal (2 * B)
              * ∫⁻ y, ENNReal.ofReal (cnormSq (modeVel ι (scaledField v) σ y))) :=
            ((hcw ι).lintegral_prod_right' (ν := volume)).const_mul _
          rw [lintegral_add_left hmo,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hLsum : ∑' ι, L ι ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hLle)
    rw [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
    exact ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hA.ne,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hZ.ne⟩
  have hLi : ∀ ι, L ι ≠ ⊤ := fun ι => ne_top_of_le_ne_top hLsum (le_tsum L ι)
  refine Summable.of_norm_bounded (g := fun ι => (L ι).toReal) (ENNReal.summable_toReal hLsum) fun ι => ?_
  unfold pairMode
  refine (norm_integral_le_lintegral_norm _).trans (ENNReal.toReal_mono (hLi ι) ?_)
  refine lintegral_mono fun σ => ?_
  refine ENNReal.ofReal_le_of_le_toReal ((norm_integral_le_lintegral_norm _).trans ?_)
  simp only [Real.norm_eq_abs]
  exact le_rfl

end Internal.MuSmooth

end Coercive

end Breakdown
