/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.GaugeKeyStatements
public import NavierStokes.Unforced.FracCell.ConjugateData
public import NavierStokes.Unforced.FracCell.MeshDataAffineModes

/-!
# The key values of the time harmonics −ν and ν are complex conjugates

The data of a perturbation are complex, one number for each time harmonic `ν` and each key of the
skeleton, and `ν` and `−ν` carry the same information. The main result is
`Breakdown.CertCell.keyHarmonic_negFreq_eq_conj`: for every key with `keyMode key = some 0` and all
fields, `keyHarmonic L (−ν) v G H Pg key` is the complex conjugate of
`keyHarmonic L ν v G H Pg key`. `Breakdown.CertCell.TreeEntry.fieldKeyConj_holds` restates it for a
tree entry, and `NavierStokes.Unforced.CertCell.CellLayerClosed` passes that to
`Breakdown.CertCell.TreeEntry.fieldGaugeHolds_of`.

## Motivation

The tree certificate has real variables, and the data of a perturbation are complex: for each
time harmonic `ν` and each key of the skeleton of the mesh (a moment of a mode on a face
segment, a value at a corner, a stream value) one complex number. The harmonics `ν` and `−ν`
carry the same information. This module proves the relation between their key values, for
keys of angular index zero. It serves the gauge statement of the cell layer (question
`unforced`).

## The idea

The cosine harmonic of a field is even in `ν` and the sine harmonic is odd. The value of a
key is linear in the field tuple, so it changes sign when the tuple does. For the angular
index zero the modes of a real field are real, so the value of the key is real. Hence
`keyHarmonic L (−ν) = keyValue(cos) − i keyValue(sin)` is the conjugate of
`keyHarmonic L ν = keyValue(cos) + i keyValue(sin)`. The pressure keys need care: they use the
potential of the pressure field normalized by its mean over the unit ball. Two potentials of
one field differ by a constant almost everywhere, so the normalized potential of `−Q` is
minus the one of `Q` almost everywhere, and the moments do not see null sets.

## Main results

* **all** `Breakdown.CertCell.keyHarmonic_negFreq_eq_conj`: for every cell layout `L`, all
  fields `v`, `G`, `H`, `Pg`, every `ν` and every key with `keyMode key = some 0`,
  `keyHarmonic L (−ν) v G H Pg key` is the complex conjugate of `keyHarmonic L ν v G H Pg key`.
* **all** `Breakdown.CertCell.TreeEntry.fieldKeyConj_holds`: every tree entry `T` satisfies
  `T.FieldKeyConjHolds`, the same statement for the key layout of `T`.
* **general lemma** `Breakdown.CertCell.KeyConjInternal.keyValue_negField`,
  `Breakdown.CertCell.KeyConjInternal.keyValue_conj_of_modeZero`: `keyValue L (−x) key =
  −keyValue L x key`, and the value of a key of angular index zero is real.
* **general lemma** `Breakdown.CertCell.KeyConjInternal.headPotential_negField`,
  `Breakdown.CertCell.KeyConjInternal.headPressure_negField`: the normalized potential of `−Q`
  is minus that of `Q` almost everywhere, and so is the pressure mode of a negated tuple.
* **general lemma** `Breakdown.CertCell.KeyConjInternal.isPotentialOf_neg`: minus a potential of `Q`
  is a potential of `−Q`.

There are 20 further lemmas: the same sign rules for the modes of a layout, the reality of
the modes of angular index zero, the conjugate of a pressure mode, and auxiliary facts on
potentials.

## Relations

The propositions are defined in `NavierStokes.Unforced.CertCell.GaugeKeyStatements`, and
`Breakdown.CertCell.keyHarmonic` in `NavierStokes.Unforced.CertCell.TopStatements`. The module
uses the fractional cell folder for conjugate data and potentials
(`NavierStokes.Unforced.FracCell.ConjugateData`,
`NavierStokes.Unforced.FracCell.MeshDataAffineModes`). That two potentials of one field differ
by a constant almost everywhere is
`Breakdown.CellCert.CellFormula.MeshGaugeLinearPotential.pot_zero_grad`.
`Breakdown.CertCell.fieldGauge_closed` (`NavierStokes.Unforced.CertCell.CellLayerClosed`) uses
`fieldKeyConj_holds`; `NavierStokes.Unforced.CertCell.RowsMatchAssemble` uses
`keyHarmonic_negFreq_eq_conj`, and `NavierStokes.Unforced.CertCell.RowsMatchConj` uses the sign
rules.

The module uses the shared lemmas `Breakdown.CertCell.CellCalculus.cosTuple_negFreq` and
`Breakdown.CertCell.CellCalculus.sinTuple_negFreq` of
`NavierStokes.Unforced.CertCell.CellCalculusStatements`, and
`Breakdown.CellCert.CellFormula.moment_negField`, `Breakdown.CellCert.CellFormula.height_neg` and
`Breakdown.CellCert.CellFormula.corner_neg` of
`NavierStokes.Unforced.FracCell.StatementDefsLemmas.CellFormula`.

## What stays open

Nothing: the statements are proved for all fields, without integrability hypotheses.
-/

@[expose] public section

open MeasureTheory ComplexConjugate

noncomputable section

namespace Breakdown

namespace CertCell

namespace KeyConjInternal

open SteadyCert CellCert.CellAnalysis CellCert.CellFormula CellCalculus
open Breakdown.FracInternal.MeshDataAffineModes

/-- Minus a potential of `Q` is a potential of `−Q`. -/
theorem isPotentialOf_neg {Q : Space → Space} {q : Space → ℝ} (h : IsPotentialOf Q q) :
    IsPotentialOf (-Q) (fun y => -q y) := by
  obtain ⟨hm, hs, hi⟩ := h
  refine ⟨hm.neg, ?_, ?_⟩
  · simpa only [neg_sq] using hs
  · intro φ hφ j
    simp only [mul_neg, Pi.neg_apply, inner_neg_left, integral_neg, hi φ hφ j]

theorem potentialOf_spec_of_exists {Q : Space → Space} (h : ∃ q, IsPotentialOf Q q) :
    IsPotentialOf Q (potentialOf Q) := by
  unfold potentialOf
  rw [dite_eq_left h]
  exact h.choose_spec

theorem potentialOf_of_not_exists {Q : Space → Space} (h : ¬ ∃ q, IsPotentialOf Q q) :
    potentialOf Q = fun _ => 0 := by
  unfold potentialOf
  rw [dite_eq_right h]

theorem headPotential_negField (Q : Space → Space) :
    headPotential (-Q) =ᵐ[volume] fun y => -headPotential Q y := by
  by_cases hex : ∃ q, IsPotentialOf Q q
  · have h₁ := potentialOf_spec_of_exists hex
    have h₂ := potentialOf_spec_of_exists (⟨_, isPotentialOf_neg h₁⟩ : ∃ q, IsPotentialOf (-Q) q)
    obtain ⟨C, hC⟩ := Breakdown.CellCert.CellFormula.MeshGaugeLinearPotential.pot_zero_grad h₂ (isPotentialOf_neg h₁)
    have hint : Integrable (potentialOf Q) (volume.restrict (Metric.ball (0 : Space) 1)) :=
      ((pot_locInt h₁).integrableOn_isCompact (isCompact_closedBall 0 1)).mono_set Metric.ball_subset_closedBall
    have : IsFiniteMeasure (volume.restrict (Metric.ball (0 : Space) 1)) :=
      isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
    have : NeZero (volume.restrict (Metric.ball (0 : Space) 1)) :=
      ⟨by rw [Ne, Measure.restrict_eq_zero]; exact (Metric.measure_ball_pos volume (0 : Space) one_pos).ne'⟩
    have hmean : ⨍ z in Metric.ball (0 : Space) 1, potentialOf (-Q) z =
        -(⨍ z in Metric.ball (0 : Space) 1, potentialOf Q z) + C := by
      rw [average_congr (ae_restrict_of_ae hC)]
      have e : ⨍ z in Metric.ball (0 : Space) 1, (-potentialOf Q z + C) =
          (⨍ z in Metric.ball (0 : Space) 1, -potentialOf Q z) + ⨍ _z in Metric.ball (0 : Space) 1, C := by
        have hneg : Integrable (fun z => -potentialOf Q z) (volume.restrict (Metric.ball (0 : Space) 1)) := hint.neg
        rw [average_eq, average_eq, average_eq, integral_add hneg (integrable_const C), smul_add]
      rw [e, average_fun_neg, average_const]
    filter_upwards [hC] with y hy
    simp only [headPotential, hy, hmean]
    ring
  · have hex' : ¬ ∃ q, IsPotentialOf (-Q) q := by
      rintro ⟨q, hq⟩
      apply hex
      refine ⟨fun y => -q y, ?_⟩
      simpa only [neg_neg] using isPotentialOf_neg hq
    refine Filter.Eventually.of_forall (fun y => ?_)
    simp only [headPotential, potentialOf_of_not_exists hex, potentialOf_of_not_exists hex', sub_zero, neg_zero,
      MeasureTheory.average_zero]

theorem presMode_ae_negPot {P P' : Space → ℝ} (h : P' =ᵐ[volume] fun y => -P y) (m : ℕ) (n : ℤ) :
    ∀ᵐ p : ℝ × ℝ, presMode m n P' p.1 p.2 = -presMode m n P p.1 p.2 := by
  obtain ⟨C, hC⟩ := pres_refl m n
  refine ae_transfer (F := fun p : ℝ × ℝ => presMode m n P' p.1 p.2 = -presMode m n P p.1 p.2) ?_ (fun p hp => ?_)
  · filter_upwards [ae_circle_eq h] with p hp h0
    show presMode m n P' p.1 p.2 = -presMode m n P p.1 p.2
    rw [pres_ioo, pres_ioo, ← mul_neg, ← integral_neg]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hp h0] with θ hθ
    simp only [hθ, presKernel, Complex.ofReal_neg, mul_neg]
  · have hp' : presMode m n P' (-p.1) p.2 = -presMode m n P (-p.1) p.2 := hp
    show presMode m n P' p.1 p.2 = -presMode m n P p.1 p.2
    rw [hC P' p, hC P p, hp']
    ring

theorem headPressure_negField (L : CellLayout) {k : ℕ} (x : CellCert.Assembly.FieldTuple k) (n : ℤ) :
    ∀ᵐ p : ℝ × ℝ, headPressure L n (-x) p = (-headPressure L n x) p := by
  filter_upwards [presMode_ae_negPot (headPotential_negField x.2.2.2.2) L.order n] with p hp
  exact hp

theorem keyValue_negField (L : CellLayout) {k : ℕ} (x : CellCert.Assembly.FieldTuple k)
    (key : CellCert.CellCoordinates.SkeletonKey) : keyValue L (-x) key = -keyValue L x key := by
  cases key with
  | velocity n rad lev lo hi t a d =>
      simp only [keyValue, CellCert.CellFormula.velMode_negField, CellCert.CellFormula.gradModeOf_negField, CellCert.CellFormula.moment_negField]
  | gradient n rad lev lo hi t a d =>
      simp only [keyValue, CellCert.CellFormula.gradModeOf_negField, CellCert.CellFormula.secondModeOf_negField, CellCert.CellFormula.moment_negField]
      split_ifs <;> rfl
  | pressure n rad lev lo hi t d =>
      simp only [keyValue]
      rw [CellCert.CellFormula.moment_congr_ae _ _ (headPressure_negField L x n), CellCert.CellFormula.pressureGradMode_negField, CellCert.CellFormula.pressureGradMode_negField,
        CellCert.CellFormula.moment_negField]
  | corner n p a =>
      simp only [keyValue, CellCert.CellFormula.velMode_negField, CellCert.CellFormula.gradModeOf_negField, CellCert.CellFormula.secondModeOf_negField, CellCert.CellFormula.corner_neg]
  | stream p =>
      simp only [keyValue, CellCert.CellFormula.velMode_negField, CellCert.CellFormula.gradModeOf_negField, CellCert.CellFormula.height_neg]
  | private_ =>
      simp [keyValue]

section Real

variable (L : CellLayout) {k : ℕ} (x : CellCert.Assembly.FieldTuple k)

theorem headPressure_zero_conj : (fun p => conj (headPressure L 0 x p)) = headPressure L 0 x := by
  funext p
  simp only [headPressure]
  rw [CellCert.CellFormula.conj_presMode, neg_zero]

theorem keyValue_conj_of_modeZero (key : CellCert.CellCoordinates.SkeletonKey) (h : GaugeKey.keyMode key = some 0) :
    conj (keyValue L x key) = keyValue L x key := by
  cases key with
  | velocity n rad lev lo hi t a d =>
      simp only [GaugeKey.keyMode, Option.some.injEq] at h
      subst h
      simp only [keyValue, ConjugateDataInternal.conj_segMoment, CellCert.CellFormula.velMode_real, CellCert.CellFormula.gradModeOf_real]
  | gradient n rad lev lo hi t a d =>
      simp only [GaugeKey.keyMode, Option.some.injEq] at h
      subst h
      simp only [keyValue]
      split_ifs <;>
        simp only [ConjugateDataInternal.conj_segMoment, CellCert.CellFormula.gradModeOf_real, CellCert.CellFormula.secondModeOf_real]
  | pressure n rad lev lo hi t d =>
      simp only [GaugeKey.keyMode, Option.some.injEq] at h
      subst h
      simp only [keyValue, ConjugateDataInternal.conj_segMoment, headPressure_zero_conj, CellCert.CellFormula.pressureGradMode_real]
  | corner n p a =>
      simp only [GaugeKey.keyMode, Option.some.injEq] at h
      subst h
      simp only [keyValue, ConjugateDataInternal.conj_corner, CellCert.CellFormula.velMode_real, CellCert.CellFormula.gradModeOf_real,
        CellCert.CellFormula.secondModeOf_real]
  | stream p =>
      simp only [keyValue, ConjugateDataInternal.conj_heightStrip, CellCert.CellFormula.velMode_real, CellCert.CellFormula.gradModeOf_real]
  | private_ =>
      simp [keyValue]

end Real

end KeyConjInternal

open KeyConjInternal in
/-- For a key with `keyMode key = some 0`, `keyHarmonic L (-ν) v G H Pg key` is the complex
conjugate of `keyHarmonic L ν v G H Pg key`. This holds for every cell layout `L`, all fields `v`,
`G`, `H`, `Pg` and every integer `ν`. -/
theorem keyHarmonic_negFreq_eq_conj (L : CellCert.CellFormula.CellLayout) (ν : ℤ) (v : ℝ → Space → Space)
    (G : ℝ → Space → (Space →L[ℝ] Space)) (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space))
    (Pg : ℝ → Space → Space) (key : CellCert.CellCoordinates.SkeletonKey) (h : GaugeKey.keyMode key = some 0) :
    keyHarmonic L (-ν) v G H Pg key = conj (keyHarmonic L ν v G H Pg key) := by
  unfold keyHarmonic
  rw [CellCalculus.cosTuple_negFreq, CellCalculus.sinTuple_negFreq, keyValue_negField, map_add, map_mul, Complex.conj_I,
    keyValue_conj_of_modeZero L _ key h, keyValue_conj_of_modeZero L _ key h]
  ring

namespace TreeEntry

variable {k : ℕ} {C : Type} {nE nM : ℕ} {D : CellLayerData k C nE nM} {R : CellCalculus.CellCalculusEntry D}
  (T : TreeEntry D R)

/-- Every tree entry `T` satisfies `T.FieldKeyConjHolds`. That is, for every key with
`keyMode key = some 0`, all fields `v`, `G`, `H`, `Pg` and every integer `ν`,
`keyHarmonic T.keyLayout (-ν) v G H Pg key` is the complex conjugate of
`keyHarmonic T.keyLayout ν v G H Pg key`. -/
theorem fieldKeyConj_holds : T.FieldKeyConjHolds :=
  fun ν v G H Pg key h => keyHarmonic_negFreq_eq_conj T.keyLayout ν v G H Pg key h

end TreeEntry

end CertCell

end Breakdown
