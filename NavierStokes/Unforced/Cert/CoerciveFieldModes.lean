/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.Cert.CoerciveModeRotation
public import NavierStokes.Unforced.Cert.CoerciveRotation
public import NavierStokes.Unforced.Cert.CoerciveStatementLemmas
public import PDE.Analysis.Complex.NormSq
public import PDE.Analysis.Complex.Numbers

/-!
# The modes of a square integrable periodic field: measurability, integrability, summability

A mode of a field at `(σ, y)` is an average, against a character, over time shifts and rotations
about the axis, and we collect its measurability, integrability and summability. Under
`ModeSquareSumHolds`, `Breakdown.Coercive.Internal.FieldModes.tsum_integral_cnormSq_modeVel` gives
`Σ_ι ∫∫ |X_ι|² = ∫∫ |X|²` for a periodic field `X` that is square integrable over a period.
`NavierStokes.Unforced.Cert.CoerciveField` and `NavierStokes.Unforced.Cert.CoercivePieceField` build
the multiplier field with these facts.

## Motivation

The multiplier field and the frequency seminorm are sums over the modes of integrals of
products of mode amplitudes, so one needs to know that the modes are measurable, that their
squares are integrable and summable over the modes, and how the terms are bounded at a point.
This module collects these facts for the coercive chain; the certificate and cell chains
reach it too (question `unforced`).

## The idea

A mode of a field at `(σ, y)` is an average, against a character, over time shifts in
`[0, 1]` and rotations about the axis. If the field is measurable in `(σ, y)`, so is each
mode, by Fubini's theorem on the product with the two parameters of the average. By the
square sum identity (`ModeSquareSumHolds`), the squared modes of a periodic square integrable
field are integrable over a period and space, and their integrals sum over the modes to the
integral of the squared field. Products of two modes are then controlled by
`|ab| ≤ (a² + b²)/2` at a point and by the Cauchy–Schwarz inequality for sums. The velocity
of a perturbation is square integrable only locally, so it is cut to a ball (`ballPart`);
this does not change the modes inside the ball.

## Main results

* **definition** `Breakdown.Coercive.Internal.FieldModes.IsSquareField`: measurable in
  `(σ, y)`, of period one in time, and square integrable over a period and space;
  `Breakdown.Coercive.Internal.FieldModes.slab` is the measure of a period times space.
* **general lemma** `Breakdown.Coercive.Internal.FieldModes.aestronglyMeasurable_modeVel`,
  `Breakdown.Coercive.Internal.FieldModes.aestronglyMeasurable_modeGrad`: the modes of a
  measurable velocity field or gradient field are measurable in `(σ, y)`.
* **general lemma** `Breakdown.Coercive.Internal.FieldModes.integrable_cnormSq_modeVel`,
  `Breakdown.Coercive.Internal.FieldModes.integrable_cnormSq_modeGrad`: under
  `ModeSquareSumHolds`, the squared mode of a square integrable periodic field is integrable.
* **general lemma** `Breakdown.Coercive.Internal.FieldModes.tsum_integral_cnormSq_modeVel`: under
  `ModeSquareSumHolds`, `Σ_ι ∫∫ |X_ι|² = ∫∫ |X|²` for a field `X` with `IsSquareField`; the
  series is summable
  (`Breakdown.Coercive.Internal.FieldModes.summable_integral_cnormSq_modeVel`).
* **general lemma** `Breakdown.Coercive.Internal.FieldModes.abs_curlTerm_le`,
  `Breakdown.Coercive.Internal.FieldModes.abs_velTerm_le`: the bounds at a point of the two
  terms of the multiplier identity, `|Re (i e ⟨curl a, curl b⟩)| ≤ |e| (|a|² + |b|²)` and
  `|Re (i e ⟨a, b⟩)| ≤ |e| (|a|² + |b|²)/2`.
* **general lemma** `Breakdown.Coercive.Internal.FieldModes.modeVel_eq_zero`: the modes of a field
  that vanishes for `|y| > R` vanish for `|y| > R`.

There are 22 further definitions and lemmas.

* **general lemma** `Breakdown.Coercive.aem_vortAmp`, `Breakdown.Coercive.aem_gradAmp`,
  `Breakdown.Coercive.aem_vortGradAmp`, `Breakdown.Coercive.aem_velAmp`,
  `Breakdown.Coercive.aem_secondDerivAmp` and 4 more, in the last section of the file: basic facts
  that several modules use. Each has its own docstring.

## Relations

The module uses the properties of the rotation about the axis and of the mode average from
`NavierStokes.Unforced.Cert.CoerciveRotation` and
`NavierStokes.Unforced.Cert.CoerciveModeRotation`. Fourteen modules import it, among them
`NavierStokes.Unforced.Cert.CoerciveField`, `NavierStokes.Unforced.Cert.CoerciveFrequencySeminorm`,
`NavierStokes.Unforced.Cert.CoerciveAbsorb` and `NavierStokes.Unforced.Cert.CoercivePieceField`.

The module uses the shared lemmas `PDE.Analysis.tsum_sqrt_mul_sqrt_le` of
`PDE.Analysis.Topology.Series`.

The module uses the shared lemmas `Breakdown.ballPart` of `NavierStokes.Unforced.Space.Coord`.

## What stays open

The square sum identity and the local square integrability of a perturbation are hypotheses
of the lemmas that use them; other modules prove them.
-/

open PDE.Analysis

@[expose] public section

open scoped ENNReal
open MeasureTheory

noncomputable section

namespace Breakdown

namespace Coercive

namespace Internal.FieldModes

open Internal.ModeRotation

abbrev slab : Measure (ℝ × Space) := (volume.restrict (Set.Icc (0 : ℝ) 1)).prod (volume : Measure Space)

/-- The property of a field `F` on `ℝ × ℝ³`: it is measurable in `(σ, y)`, of period one in time,
and square integrable over a period and space. -/
def IsSquareField (F : ℝ → Space → Space) : Prop :=
  AEStronglyMeasurable (fun z : ℝ × Space => F z.1 z.2) volume ∧ IsTimePeriodic F ∧
    periodLIntegral (fun σ y => ‖F σ y‖ ^ 2) < ⊤

abbrev orbitDomain : Measure (((ℝ × Space) × ℝ) × ℝ) :=
  ((volume : Measure (ℝ × Space)).prod (volume.restrict (Set.Ioc (0 : ℝ) 1))).prod
    (volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi)))

theorem aestronglyMeasurable_orbit {E : Type*} [NormedAddCommGroup E] {u : ℝ × Space → E}
    (hu : AEStronglyMeasurable u volume) :
    AEStronglyMeasurable (fun w : ((ℝ × Space) × ℝ) × ℝ => u (orbitMap (w.1.2, w.2) w.1.1)) orbitDomain := by
  have hRot := axialRotationHolds_proof
  have hS : MeasurePreserving (fun w : (ℝ × ℝ) × (ℝ × Space) => (w.1, orbitMap w.1 w.2))
      (boxMeasure.prod volume) (boxMeasure.prod volume) :=
    (MeasurePreserving.id boxMeasure).skew_product continuous_orbitMap.measurable
      (Filter.Eventually.of_forall fun p => (measurePreserving_orbitMap hRot p).map_eq)
  have hF : AEStronglyMeasurable (fun w : (ℝ × ℝ) × (ℝ × Space) => u (orbitMap w.1 w.2))
      (boxMeasure.prod volume) :=
    hu.comp_snd.comp_measurePreserving hS
  have hE : MeasurePreserving (fun w : ((ℝ × Space) × ℝ) × ℝ => ((w.1.2, w.2), w.1.1))
      orbitDomain (boxMeasure.prod volume) :=
    (Measure.measurePreserving_swap (μ := (volume : Measure (ℝ × Space))) (ν := boxMeasure)).comp
      (measurePreserving_prodAssoc (volume : Measure (ℝ × Space))
        (volume.restrict (Set.Ioc (0 : ℝ) 1)) (volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))))
  exact hF.comp_measurePreserving hE

theorem aestronglyMeasurable_modeAverage {β : Type*} (ι : ℤ × ℤ) (b : β)
    (F : ℝ × Space → ℝ → ℝ → β → ℝ)
    (hF : AEStronglyMeasurable (fun w : ((ℝ × Space) × ℝ) × ℝ => F w.1.1 w.1.2 w.2 b) orbitDomain) :
    AEStronglyMeasurable (fun z : ℝ × Space => modeAverage ι (F z) b) volume := by
  have h1 : AEStronglyMeasurable (fun w : ((ℝ × Space) × ℝ) × ℝ =>
      expFactor ι w.1.2 w.2 * ((F w.1.1 w.1.2 w.2 b : ℝ) : ℂ)) orbitDomain :=
    ((continuous_expFactor ι).comp (continuous_fst.snd.prodMk continuous_snd)).aestronglyMeasurable.mul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hF)
  have h3 := h1.integral_prod_right'.integral_prod_right'
  refine (h3.const_mul (1 / (2 * Real.pi) : ℂ)).congr (ae_of_all _ fun z => ?_)
  simp only
  rw [modeAverage_eq, intervalIntegral.integral_of_le zero_le_one]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun τ => ?_)
  simp only
  rw [intervalIntegral.integral_of_le (by positivity)]

theorem aestronglyMeasurable_modeAverage_comp {E : Type*} [NormedAddCommGroup E] {β : Type*}
    (ι : ℤ × ℤ) (b : β) (c : ℝ → E → β → ℝ) (hc : Continuous (fun p : ℝ × E => c p.1 p.2 b))
    {Y : ℝ → Space → E} (hY : AEStronglyMeasurable (fun z : ℝ × Space => Y z.1 z.2) volume) :
    AEStronglyMeasurable (fun z : ℝ × Space =>
      modeAverage ι (fun τ φ j => c φ (Y (z.1 + τ) (axialRot φ z.2)) j) b) volume := by
  refine aestronglyMeasurable_modeAverage ι b (fun z τ φ j => c φ (Y (z.1 + τ) (axialRot φ z.2)) j) ?_
  have ho := aestronglyMeasurable_orbit hY
  have hm : AEStronglyMeasurable (fun w : ((ℝ × Space) × ℝ) × ℝ =>
      ((w.2, Y (orbitMap (w.1.2, w.2) w.1.1).1 (orbitMap (w.1.2, w.2) w.1.1).2) : ℝ × E)) orbitDomain :=
    continuous_snd.aestronglyMeasurable.prodMk ho
  exact hc.comp_aestronglyMeasurable hm

theorem aestronglyMeasurable_modeVel {X : ℝ → Space → Space}
    (hX : AEStronglyMeasurable (fun z : ℝ × Space => X z.1 z.2) volume) (ι : ℤ × ℤ) (i : Fin 3) :
    AEStronglyMeasurable (fun z : ℝ × Space => modeVel ι X z.1 z.2 i) volume := by
  have hc : Continuous (fun q : ℝ × Space => axialRot (-q.1) q.2 i) := by
    unfold axialRot
    fun_prop
  exact aestronglyMeasurable_modeAverage_comp ι i (fun φ x j => axialRot (-φ) x j) hc hX

theorem aestronglyMeasurable_modeGrad {G : ℝ → Space → (Space →L[ℝ] Space)}
    (hG : AEStronglyMeasurable (fun z : ℝ × Space => G z.1 z.2) volume) (ι : ℤ × ℤ)
    (ij : Fin 3 × Fin 3) :
    AEStronglyMeasurable (fun z : ℝ × Space => modeGrad ι G z.1 z.2 ij) volume := by
  have hc : Continuous (fun q : ℝ × (Space →L[ℝ] Space) =>
      axialRot (-q.1) (q.2 (axialRot q.1 (unitVector ij.2))) ij.1) := by
    unfold axialRot
    fun_prop
  exact aestronglyMeasurable_modeAverage_comp (E := Space →L[ℝ] Space) ι ij
    (fun (φ : ℝ) (A : Space →L[ℝ] Space) (kl : Fin 3 × Fin 3) =>
      axialRot (-φ) (A (axialRot φ (unitVector kl.2))) kl.1) hc hG

theorem continuous_cnormSq {β : Type*} [Fintype β] : Continuous (fun x : β → ℂ => cnormSq x) := by
  unfold cnormSq
  fun_prop

theorem slab_eq : slab = (volume : Measure (ℝ × Space)).restrict (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) := by
  show (volume.restrict (Set.Icc (0 : ℝ) 1)).prod (volume : Measure Space) = _
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]

theorem aemeasurable_modeGrad {G : ℝ → Space → (Space →L[ℝ] Space)}
    (hm : AEStronglyMeasurable (fun z : ℝ × Space => G z.1 z.2) volume) (ι : ℤ × ℤ) :
    AEMeasurable (fun z : ℝ × Space => modeGrad ι G z.1 z.2) slab := by
  rw [slab_eq]
  exact (aemeasurable_pi_iff.2 fun ij => (aestronglyMeasurable_modeGrad hm ι ij).aemeasurable).restrict

theorem aemeasurable_modeVel {X : ℝ → Space → Space}
    (hm : AEStronglyMeasurable (fun z : ℝ × Space => X z.1 z.2) volume) (ι : ℤ × ℤ) :
    AEMeasurable (fun z : ℝ × Space => modeVel ι X z.1 z.2) slab := by
  rw [slab_eq]
  exact (aemeasurable_pi_iff.2 fun i => (aestronglyMeasurable_modeVel hm ι i).aemeasurable).restrict

theorem periodLIntegral_lt_top_of_support {f : ℝ → Space → ℝ}
    (hc : Continuous (fun z : ℝ × Space => f z.1 z.2)) {R : ℝ} (hs : ∀ σ y, R < ‖y‖ → f σ y = 0) :
    periodLIntegral f < ⊤ := by
  have hK : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : Space) R) :=
    isCompact_Icc.prod (isCompact_closedBall 0 R)
  obtain ⟨Cst, hC⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  have hpt : ∀ σ ∈ Set.Icc (0 : ℝ) 1, ∀ y, ENNReal.ofReal (f σ y) ≤
      (Metric.closedBall (0 : Space) R).indicator (fun _ => ENNReal.ofReal Cst) y := by
    intro σ hσ y
    by_cases hy : y ∈ Metric.closedBall (0 : Space) R
    · rw [Set.indicator_of_mem hy]
      apply ENNReal.ofReal_le_ofReal
      have := hC (σ, y) ⟨hσ, hy⟩
      exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using this)
    · rw [Set.indicator_of_notMem hy]
      have : R < ‖y‖ := by simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hy
      simp [hs σ y this]
  unfold periodLIntegral
  calc ∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ENNReal.ofReal (f σ y)
      ≤ ∫⁻ σ in Set.Icc (0 : ℝ) 1, ENNReal.ofReal Cst * volume (Metric.closedBall (0 : Space) R) := by
        refine setLIntegral_mono' measurableSet_Icc (fun σ hσ => ?_)
        calc ∫⁻ y, ENNReal.ofReal (f σ y)
            ≤ ∫⁻ y, (Metric.closedBall (0 : Space) R).indicator (fun _ => ENNReal.ofReal Cst) y :=
              lintegral_mono (hpt σ hσ)
          _ = _ := lintegral_indicator_const measurableSet_closedBall _
    _ < ⊤ := by
        rw [setLIntegral_const]
        exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_closedBall_lt_top)
          (by simp)

theorem integrable_cnormSq_modeGrad (hPars : ModeSquareSumHolds) {G : ℝ → Space → (Space →L[ℝ] Space)}
    (hm : AEStronglyMeasurable (fun z : ℝ × Space => G z.1 z.2) volume) (hp : IsTimePeriodic G)
    (h2 : periodLIntegral (fun σ y => matSq (G σ y)) < ⊤) (ι : ℤ × ℤ) :
    Integrable (fun z : ℝ × Space => cnormSq (modeGrad ι G z.1 z.2)) slab := by
  have hmeas : AEMeasurable (fun z : ℝ × Space => cnormSq (modeGrad ι G z.1 z.2)) slab :=
    continuous_cnormSq.measurable.comp_aemeasurable (aemeasurable_modeGrad hm ι)
  have hL : ∫⁻ z, ENNReal.ofReal (cnormSq (modeGrad ι G z.1 z.2)) ∂slab < ⊤ := by
    rw [lintegral_prod _ hmeas.ennreal_ofReal]
    calc ∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ENNReal.ofReal (cnormSq (modeGrad ι G (σ, y).1 (σ, y).2))
        ≤ ∑' κ : ℤ × ℤ, ∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ENNReal.ofReal (cnormSq (modeGrad κ G σ y)) :=
          le_tsum (f := fun κ : ℤ × ℤ =>
            ∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ENNReal.ofReal (cnormSq (modeGrad κ G σ y))) ι
      _ = periodLIntegral (fun σ y => matSq (G σ y)) := (hPars.2.1 G hm hp h2).symm
      _ < ⊤ := h2
  exact (integrable_toReal_of_lintegral_ne_top hmeas.ennreal_ofReal hL.ne).congr
    (ae_of_all _ fun z => ENNReal.toReal_ofReal (cnorm_nonneg _))

theorem summable_integral_cnormSq_modeGrad (hPars : ModeSquareSumHolds)
    {G : ℝ → Space → (Space →L[ℝ] Space)}
    (hm : AEStronglyMeasurable (fun z : ℝ × Space => G z.1 z.2) volume) (hp : IsTimePeriodic G)
    (h2 : periodLIntegral (fun σ y => matSq (G σ y)) < ⊤) :
    Summable (fun ι : ℤ × ℤ => ∫ z, cnormSq (modeGrad ι G z.1 z.2) ∂slab) := by
  have e : ∀ ι : ℤ × ℤ, (∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ENNReal.ofReal (cnormSq (modeGrad ι G σ y))).toReal
      = ∫ z, cnormSq (modeGrad ι G z.1 z.2) ∂slab := by
    intro ι
    have hI := integrable_cnormSq_modeGrad hPars hm hp h2 ι
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun z => cnorm_nonneg _) hI.1,
      lintegral_prod _ hI.1.aemeasurable.ennreal_ofReal]
  refine (ENNReal.summable_toReal ?_).congr e
  rw [← hPars.2.1 G hm hp h2]
  exact h2.ne

theorem integrable_cnormSq_modeVel (hPars : ModeSquareSumHolds) {X : ℝ → Space → Space}
    (hX : IsSquareField X) (ι : ℤ × ℤ) :
    Integrable (fun z : ℝ × Space => cnormSq (modeVel ι X z.1 z.2)) slab := by
  obtain ⟨hm, hp, h2⟩ := hX
  have hmeas : AEMeasurable (fun z : ℝ × Space => cnormSq (modeVel ι X z.1 z.2)) slab :=
    continuous_cnormSq.measurable.comp_aemeasurable (aemeasurable_modeVel hm ι)
  have hL : ∫⁻ z, ENNReal.ofReal (cnormSq (modeVel ι X z.1 z.2)) ∂slab < ⊤ := by
    rw [lintegral_prod _ hmeas.ennreal_ofReal]
    calc ∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ENNReal.ofReal (cnormSq (modeVel ι X (σ, y).1 (σ, y).2))
        ≤ ∑' κ : ℤ × ℤ, ∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ENNReal.ofReal (cnormSq (modeVel κ X σ y)) :=
          le_tsum (f := fun κ : ℤ × ℤ =>
            ∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ENNReal.ofReal (cnormSq (modeVel κ X σ y))) ι
      _ = periodLIntegral (fun σ y => ‖X σ y‖ ^ 2) := (hPars.1 X hm hp h2).symm
      _ < ⊤ := h2
  exact (integrable_toReal_of_lintegral_ne_top hmeas.ennreal_ofReal hL.ne).congr
    (ae_of_all _ fun z => ENNReal.toReal_ofReal (cnorm_nonneg _))

theorem summable_integral_cnormSq_modeVel (hPars : ModeSquareSumHolds) {X : ℝ → Space → Space}
    (hX : IsSquareField X) :
    Summable (fun ι : ℤ × ℤ => ∫ z, cnormSq (modeVel ι X z.1 z.2) ∂slab) := by
  have e : ∀ ι : ℤ × ℤ, (∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ENNReal.ofReal (cnormSq (modeVel ι X σ y))).toReal
      = ∫ z, cnormSq (modeVel ι X z.1 z.2) ∂slab := by
    intro ι
    have hI := integrable_cnormSq_modeVel hPars hX ι
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun z => cnorm_nonneg _) hI.1,
      lintegral_prod _ hI.1.aemeasurable.ennreal_ofReal]
  refine (ENNReal.summable_toReal ?_).congr e
  rw [← hPars.1 X hX.1 hX.2.1 hX.2.2]
  exact hX.2.2.ne

/-- If `ModeSquareSumHolds`, then `Σ_ι ∫∫ |X_ι|² = ∫∫ |X|²` for a field `X` with `IsSquareField`,
with the integrals over a period and space. Here `X_ι` is the mode `modeVel ι X`, the sum is over
all `ι` in `ℤ × ℤ`, and the series is summable by
`Breakdown.Coercive.Internal.FieldModes.summable_integral_cnormSq_modeVel`. `ModeSquareSumHolds`
states this identity in `[0, ∞]` for periodic square integrable fields, with its analogues for
gradients, second derivatives and pairings. -/
theorem tsum_integral_cnormSq_modeVel (hPars : ModeSquareSumHolds) {X : ℝ → Space → Space}
    (hX : IsSquareField X) :
    ∑' ι : ℤ × ℤ, ∫ z, cnormSq (modeVel ι X z.1 z.2) ∂slab =
      (periodLIntegral (fun σ y => ‖X σ y‖ ^ 2)).toReal := by
  have e : ∀ ι : ℤ × ℤ, ∫ z, cnormSq (modeVel ι X z.1 z.2) ∂slab =
      (∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ENNReal.ofReal (cnormSq (modeVel ι X σ y))).toReal := by
    intro ι
    have hI := integrable_cnormSq_modeVel hPars hX ι
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun z => cnorm_nonneg _) hI.1,
      lintegral_prod _ hI.1.aemeasurable.ennreal_ofReal]
  have hP := hPars.1 X hX.1 hX.2.1 hX.2.2
  have hfin : ∀ ι : ℤ × ℤ,
      (∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ENNReal.ofReal (cnormSq (modeVel ι X σ y))) ≠ ⊤ := by
    intro ι
    refine ne_top_of_le_ne_top hX.2.2.ne ?_
    rw [hP]
    exact le_tsum (f := fun κ : ℤ × ℤ =>
      ∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ENNReal.ofReal (cnormSq (modeVel κ X σ y))) ι
  rw [tsum_congr e, ← ENNReal.tsum_toReal_eq hfin, ← hP]

theorem isSquareField_of_continuous {X : ℝ → Space → Space}
    (hc : Continuous (fun z : ℝ × Space => X z.1 z.2)) (hp : IsTimePeriodic X) {R : ℝ}
    (hs : ∀ σ y, R < ‖y‖ → X σ y = 0) : IsSquareField X := by
  refine ⟨hc.aestronglyMeasurable, hp, periodLIntegral_lt_top_of_support
    ((continuous_norm.comp hc).pow 2) (R := R) (fun σ y hy => ?_)⟩
  simp [hs σ y hy]

theorem norm_cdot_le (x z : Fin 3 → ℂ) : ‖cdot x z‖ ≤ (cnormSq x + cnormSq z) / 2 := by
  unfold cdot cnormSq
  refine (norm_sum_le _ _).trans ?_
  rw [← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_le_sum (fun i _ => ?_)
  rw [norm_mul, Complex.norm_conj]
  nlinarith [sq_nonneg (‖x i‖ - ‖z i‖)]

theorem curlOfGrad_apply (g : Fin 3 × Fin 3 → ℂ) :
    curlOfGrad g 0 = g (2, 1) - g (1, 2) ∧ curlOfGrad g 1 = g (0, 2) - g (2, 0) ∧
      curlOfGrad g 2 = g (1, 0) - g (0, 1) := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [curlOfGrad, alternatingSymbol, Fin.sum_univ_three] <;> ring

theorem cnormSq_curlOfGrad_le (g : Fin 3 × Fin 3 → ℂ) : cnormSq (curlOfGrad g) ≤ 2 * cnormSq g := by
  obtain ⟨h0, h1, h2⟩ := curlOfGrad_apply g
  unfold cnormSq
  rw [Fin.sum_univ_three, h0, h1, h2, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_three]
  nlinarith [norm_sub_sq_le_two_mul (g (2, 1)) (g (1, 2)), norm_sub_sq_le_two_mul (g (0, 2)) (g (2, 0)),
    norm_sub_sq_le_two_mul (g (1, 0)) (g (0, 1)), sq_nonneg ‖g (0, 0)‖, sq_nonneg ‖g (1, 1)‖,
    sq_nonneg ‖g (2, 2)‖]

theorem abs_curlTerm_le (e : ℝ) (a b : Fin 3 × Fin 3 → ℂ) :
    |(Complex.I * (e : ℂ) * cdot (curlOfGrad a) (curlOfGrad b)).re| ≤ |e| * (cnormSq a + cnormSq b) := by
  refine (abs_re_I_mul_le e _).trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg e))
  refine (norm_cdot_le _ _).trans ?_
  linarith [cnormSq_curlOfGrad_le a, cnormSq_curlOfGrad_le b]

theorem abs_velTerm_le (e : ℝ) (a b : Fin 3 → ℂ) :
    |(Complex.I * (e : ℂ) * cdot a b).re| ≤ |e| * ((cnormSq a + cnormSq b) / 2) :=
  (abs_re_I_mul_le e _).trans (mul_le_mul_of_nonneg_left (norm_cdot_le a b) (abs_nonneg e))

theorem gradField_periodic {ψ : ℝ → Space → Space} (hp : IsTimePeriodic ψ) :
    IsTimePeriodic (gradField ψ) := by
  intro σ y
  unfold gradField
  rw [show ψ (σ + 1) = ψ σ from funext (hp σ)]

theorem gradField_eq_zero {ψ : ℝ → Space → Space} {R : ℝ} (hs : ∀ σ y, R < ‖y‖ → ψ σ y = 0)
    (σ : ℝ) (y : Space) (hy : R < ‖y‖) : gradField ψ σ y = 0 := by
  unfold gradField
  have h : ψ σ =ᶠ[nhds y] fun _ => (0 : Space) := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hy] with x hx
    exact hs σ x hx
  rw [h.fderiv_eq]
  exact fderiv_const_apply _

theorem isSquareField_ballPart (hLoc : PerturbationLocalSquareIntegrabilityHolds)
    {Γ : Set Symmetry} {P : ℝ} {v : ℝ → Space → Space} {G : ℝ → Space → (Space →L[ℝ] Space)}
    {H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)} {g : ℝ → Space → Space}
    (hv : IsPerturbation Γ P v G H g) (R : ℝ) : IsSquareField (ballPart R v) := by
  refine ⟨?_, ?_, ?_⟩
  · have e : (fun z : ℝ × Space => ballPart R v z.1 z.2) =
        (Set.univ ×ˢ Metric.closedBall (0 : Space) R).indicator (fun z : ℝ × Space => v z.1 z.2) := by
      funext z
      unfold ballPart Set.indicator
      by_cases h : z.2 ∈ Metric.closedBall (0 : Space) R <;> simp [h]
    rw [e]
    exact hv.measurable_velocity.indicator (MeasurableSet.univ.prod measurableSet_closedBall)
  · intro σ y
    unfold ballPart
    rw [show v (σ + 1) = v σ from funext (hv.periodic_velocity σ)]
  · have e : ∀ σ, ∫⁻ y, ENNReal.ofReal (‖ballPart R v σ y‖ ^ 2) =
        ∫⁻ y in Metric.closedBall (0 : Space) R, ENNReal.ofReal (‖v σ y‖ ^ 2) := by
      intro σ
      rw [← lintegral_indicator measurableSet_closedBall]
      congr 1
      funext y
      unfold ballPart
      by_cases hy : y ∈ Metric.closedBall (0 : Space) R
      · simp only [Set.indicator_of_mem hy]
      · simp only [Set.indicator_of_notMem hy, norm_zero]
        simp
    unfold periodLIntegral
    simp_rw [e]
    exact hLoc Γ P v G H g hv R

theorem modeVel_ballPart {R : ℝ} (v : ℝ → Space → Space) (ι : ℤ × ℤ) (σ : ℝ) {y : Space}
    (hy : ‖y‖ ≤ R) : modeVel ι (ballPart R v) σ y = modeVel ι v σ y := by
  unfold modeVel
  congr 1
  funext τ φ i
  have hm : axialRot φ y ∈ Metric.closedBall (0 : Space) R := by
    rw [mem_closedBall_zero_iff, rot_norm]
    exact hy
  simp only [ballPart, Set.indicator_of_mem hm]

/-- The modes of a field that vanishes for `|y| > R` vanish for `|y| > R`. -/
theorem modeVel_eq_zero {X : ℝ → Space → Space} {R : ℝ} (hs : ∀ σ y, R < ‖y‖ → X σ y = 0)
    (ι : ℤ × ℤ) (σ : ℝ) {y : Space} (hy : R < ‖y‖) : modeVel ι X σ y = 0 := by
  have h0 : ∀ τ φ, X (σ + τ) (axialRot φ y) = 0 := fun τ φ =>
    hs _ _ (by rw [rot_norm]; exact hy)
  funext i
  simp only [modeVel, modeAverage, h0, axialRot_zero_vec, PiLp.zero_apply, Complex.ofReal_zero, mul_zero,
    intervalIntegral.integral_zero, Pi.zero_apply]

end Internal.FieldModes

end Coercive

end Breakdown

/-! ### Lemmas shared by several modules -/

namespace Breakdown

open MeasureTheory in
open scoped ContDiff ENNReal in
/-- Let `β` be a finite type and `a : ℝ × ℝ³ → β → ℂ` with every component `z ↦ a z b` almost
everywhere strongly measurable. Then `z ↦ √(cnormSq (a z))` is almost everywhere measurable,
where `cnormSq x = ∑ b, ‖x b‖ ^ 2`. -/
theorem aem_sqrt_cnormSq {β : Type*} [Fintype β] {a : ℝ × Space → β → ℂ}
    (ha : ∀ b, AEStronglyMeasurable (fun z => a z b) volume) :
    AEMeasurable (fun z => Real.sqrt (cnormSq (a z))) volume :=
  Real.continuous_sqrt.measurable.comp_aemeasurable
    (Coercive.Internal.FieldModes.continuous_cnormSq.measurable.comp_aemeasurable
      (aemeasurable_pi_iff.2 fun b => (ha b).aemeasurable))

open MeasureTheory in
open scoped ENNReal in
/-- If `(σ, y) ↦ H σ y`, a field with values in `ℝ³ →L[ℝ] ℝ³ →L[ℝ] ℝ³`, is almost everywhere
strongly measurable on `ℝ × ℝ³`, then for every `ξ : ℤ × ℤ` and every triple of indices `ijl`
the map `(σ, y) ↦ modeSecondDeriv ξ H σ y ijl` is almost everywhere strongly measurable. The
integrand of the mode depends continuously on the angle and on the value of `H`. -/
theorem aesm_modeSecondDeriv {H : ℝ → Breakdown.Space → (Breakdown.Space →L[ℝ] Breakdown.Space →L[ℝ] Breakdown.Space)}
    (hH : AEStronglyMeasurable (fun z : ℝ × Breakdown.Space => H z.1 z.2) volume) (ξ : ℤ × ℤ)
    (ijl : Fin 3 × Fin 3 × Fin 3) :
    AEStronglyMeasurable (fun z : ℝ × Breakdown.Space => modeSecondDeriv ξ H z.1 z.2 ijl) volume := by
  have hc : Continuous (fun q : ℝ × (Breakdown.Space →L[ℝ] Breakdown.Space →L[ℝ] Breakdown.Space) =>
      axialRot (-q.1) (q.2 (axialRot q.1 (unitVector ijl.2.1)) (axialRot q.1 (unitVector ijl.2.2))) ijl.1) := by
    unfold axialRot
    fun_prop
  exact Coercive.Internal.FieldModes.aestronglyMeasurable_modeAverage_comp
    (E := Breakdown.Space →L[ℝ] Breakdown.Space →L[ℝ] Breakdown.Space) ξ ijl
    (fun (φ : ℝ) (A : Breakdown.Space →L[ℝ] Breakdown.Space →L[ℝ] Breakdown.Space) (abc : Fin 3 × Fin 3 × Fin 3) =>
      axialRot (-φ) (A (axialRot φ (unitVector abc.2.1)) (axialRot φ (unitVector abc.2.2))) abc.1) hc hH

end Breakdown

namespace Breakdown.Coercive.Internal.ModeRotation

section

open MeasureTheory
open scoped ContDiff ENNReal

/-- Let `G₁`, `G₂` be fields of continuous linear maps of `ℝ³` and `z` a point of `ℝ × ℝ³` such that
`p ↦ G₁ (z.1 + p.1) (axialRot p.2 z.2)` and the same map for `G₂` are integrable for
`boxMeasure`. Then for every `ι`, the mode `modeGrad ι` of `G₁ - G₂` at `z` is
`modeGrad ι G₁ z.1 z.2 - modeGrad ι G₂ z.1 z.2`. -/
theorem modeGrad_sub {G₁ G₂ : ℝ → Space → (Space →L[ℝ] Space)} {z : ℝ × Space}
    (h₁ : Integrable (fun p : ℝ × ℝ => G₁ (z.1 + p.1) (axialRot p.2 z.2)) boxMeasure)
    (h₂ : Integrable (fun p : ℝ × ℝ => G₂ (z.1 + p.1) (axialRot p.2 z.2)) boxMeasure) (ι : ℤ × ℤ) :
    modeGrad ι (fun σ y => G₁ σ y - G₂ σ y) z.1 z.2 = modeGrad ι G₁ z.1 z.2 - modeGrad ι G₂ z.1 z.2 := by
  funext ij
  unfold modeGrad
  rw [Pi.sub_apply, ← modeAverage_sub ι _ _ ij (integrable_gradComponent axialRotationHolds_proof h₁ ij)
    (integrable_gradComponent axialRotationHolds_proof h₂ ij)]
  congr 1
  funext τ φ kl
  rw [sub_apply, axialRot_sub, PiLp.sub_apply]

/-- Let `v₁`, `v₂ : ℝ → ℝ³ → ℝ³` and a point `z` of `ℝ × ℝ³` be such that
`p ↦ v₁ (z.1 + p.1) (axialRot p.2 z.2)` and the same map for `v₂` are integrable for
`boxMeasure`. Then for every `ι`, the mode `modeVel ι` of `v₁ - v₂` at `z` is
`modeVel ι v₁ z.1 z.2 - modeVel ι v₂ z.1 z.2`. -/
theorem modeVel_sub {v₁ v₂ : ℝ → Space → Space} {z : ℝ × Space}
    (h₁ : Integrable (fun p : ℝ × ℝ => v₁ (z.1 + p.1) (axialRot p.2 z.2)) boxMeasure)
    (h₂ : Integrable (fun p : ℝ × ℝ => v₂ (z.1 + p.1) (axialRot p.2 z.2)) boxMeasure) (ι : ℤ × ℤ) :
    modeVel ι (fun σ y => v₁ σ y - v₂ σ y) z.1 z.2 = modeVel ι v₁ z.1 z.2 - modeVel ι v₂ z.1 z.2 := by
  funext i
  unfold modeVel
  rw [Pi.sub_apply, ← modeAverage_sub ι _ _ i (integrable_velComponent axialRotationHolds_proof h₁ i)
    (integrable_velComponent axialRotationHolds_proof h₂ i)]
  congr 1
  funext τ φ j
  rw [axialRot_sub, PiLp.sub_apply]

end

end Breakdown.Coercive.Internal.ModeRotation

namespace Breakdown.Coercive

section

open MeasureTheory
open scoped ContDiff ENNReal

/-- If `(σ, y) ↦ K σ y`, a field of continuous linear maps of `ℝ³`, is almost everywhere strongly
measurable on `ℝ × ℝ³`, then for every `ι : ℤ × ℤ` the amplitude `(σ, y) ↦ vortAmp K ι σ y`,
the square root of `cnormSq (curlOfGrad (modeGrad ι K σ y))`, is almost everywhere measurable. -/
theorem aem_vortAmp {K : ℝ → Space → (Space →L[ℝ] Space)}
    (hK : AEStronglyMeasurable (fun z : ℝ × Space => K z.1 z.2) volume)
    (ι : ℤ × ℤ) : AEMeasurable (fun z : ℝ × Space => vortAmp K ι z.1 z.2) volume := by
  refine aem_sqrt_cnormSq (a := fun z => curlOfGrad (modeGrad ι K z.1 z.2)) fun i => ?_
  unfold curlOfGrad
  exact Finset.aestronglyMeasurable_fun_sum _ fun j _ => Finset.aestronglyMeasurable_fun_sum _ fun l _ =>
    (Internal.FieldModes.aestronglyMeasurable_modeGrad hK ι (l, j)).const_mul _

/-- If `(σ, y) ↦ K σ y`, a field with values in `ℝ³ →L[ℝ] ℝ³ →L[ℝ] ℝ³`, is almost everywhere
strongly measurable on `ℝ × ℝ³`, then for every `ι : ℤ × ℤ` the amplitude
`(σ, y) ↦ vortGradAmp K ι σ y`, the square root of
`cnormSq (curlGradOfSecondDeriv (modeSecondDeriv ι K σ y))`, is almost everywhere measurable. -/
theorem aem_vortGradAmp {K : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)}
    (hK : AEStronglyMeasurable (fun z : ℝ × Space => K z.1 z.2) volume)
    (ι : ℤ × ℤ) : AEMeasurable (fun z : ℝ × Space => vortGradAmp K ι z.1 z.2) volume := by
  refine aem_sqrt_cnormSq (a := fun z => curlGradOfSecondDeriv (modeSecondDeriv ι K z.1 z.2)) fun il => ?_
  unfold curlGradOfSecondDeriv
  exact Finset.aestronglyMeasurable_fun_sum _ fun j _ => Finset.aestronglyMeasurable_fun_sum _ fun m _ =>
    (aesm_modeSecondDeriv hK ι (m, il.2, j)).const_mul _

/-- If `(σ, y) ↦ K σ y`, a field with values in `ℝ³ →L[ℝ] ℝ³ →L[ℝ] ℝ³`, is almost everywhere
strongly measurable on `ℝ × ℝ³`, then for every `ι : ℤ × ℤ` the amplitude
`(σ, y) ↦ secondDerivAmp K ι σ y`, the square root of `cnormSq (modeSecondDeriv ι K σ y)`, is
almost everywhere measurable. -/
theorem aem_secondDerivAmp {K : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)}
    (hK : AEStronglyMeasurable (fun z : ℝ × Space => K z.1 z.2) volume)
    (ι : ℤ × ℤ) : AEMeasurable (fun z : ℝ × Space => secondDerivAmp K ι z.1 z.2) volume :=
  aem_sqrt_cnormSq fun ijl => aesm_modeSecondDeriv hK ι ijl

/-- If the field `(σ, y) ↦ X σ y` with values in `ℝ³` is almost everywhere strongly measurable on
`ℝ × ℝ³`, then for every `ι : ℤ × ℤ` the amplitude `(σ, y) ↦ velAmp X ι σ y`, the square root of
`cnormSq (modeVel ι X σ y)`, is almost everywhere measurable. -/
theorem aem_velAmp {X : ℝ → Space → Space} (hX : AEStronglyMeasurable (fun z : ℝ × Space => X z.1 z.2) volume)
    (ι : ℤ × ℤ) : AEMeasurable (fun z : ℝ × Space => velAmp X ι z.1 z.2) volume :=
  aem_sqrt_cnormSq fun i => Internal.FieldModes.aestronglyMeasurable_modeVel hX ι i

/-- If `(σ, y) ↦ K σ y`, a field of continuous linear maps of `ℝ³`, is almost everywhere strongly
measurable on `ℝ × ℝ³`, then for every `ι : ℤ × ℤ` the amplitude `(σ, y) ↦ gradAmp K ι σ y`,
the square root of `cnormSq (modeGrad ι K σ y)`, is almost everywhere measurable. -/
theorem aem_gradAmp {K : ℝ → Space → (Space →L[ℝ] Space)}
    (hK : AEStronglyMeasurable (fun z : ℝ × Space => K z.1 z.2) volume)
    (ι : ℤ × ℤ) : AEMeasurable (fun z : ℝ × Space => gradAmp K ι z.1 z.2) volume :=
  aem_sqrt_cnormSq fun ij => Internal.FieldModes.aestronglyMeasurable_modeGrad hK ι ij

end

end Breakdown.Coercive
