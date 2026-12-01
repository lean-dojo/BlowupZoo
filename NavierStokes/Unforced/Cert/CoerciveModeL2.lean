/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Cert.CoerciveRotation
public import NavierStokes.Unforced.Cert.StatementLemmas
import PDE.Analysis.Scalar.Inequalities.Basic

/-!
# Square integrable periodic fields and sums over their modes

Sums over the modes of weighted products of mode coefficients define the multiplier field, and they
must converge and depend continuously on the fields. Under `ModeSquareSumHolds`,
`Breakdown.Coercive.ModeL2Internal.weightedMode_tendsto` shows for square fields that
`∫₀¹∫ |X_n - Y|² → 0` implies `Σ_ι T_ι(U, X_n) → Σ_ι T_ι(U, Y)`, where
`T_ι(U, X) = ∫₀¹∫ Re(i wt_ι ⟨U_ι, X_ι⟩)`. Here a square field is periodic and square integrable over
a period, and the weights `wt_ι` are bounded.
`NavierStokes.Unforced.Cert.CoerciveSmoothPiecePairingSplit` and
`NavierStokes.Unforced.Cert.ExtendedCoercivePairingSplit` use it to pass to limits.

## Motivation

The multiplier field of the coercive estimate is defined through sums over all modes of
weighted products of mode coefficients. The sums must converge, and they must depend
continuously on the fields, so that identities proved for smooth fields pass to limits. This
module proves both for fields that are square integrable over one period. It serves the
coercive estimate of a certificate (question `unforced`); the coercive and cell chains reach
it.

## The idea

A square field (`IsSquareField`) is a measurable field of period one in time with
`∫₀¹∫ |F|² < ∞`. Integrals are taken on the slab `[0, 1] × ℝ³`. The proposition
`ModeSquareSumHolds` is the Parseval identity for the modes: `∫₀¹∫ |X|² = Σ_ι ∫₀¹∫ |X_ι|²`,
with its polarized form for two fields. It is a hypothesis of the lemmas here. From it each
`|X_ι|²` is integrable on the slab, and by `|a - b|² = |a|² + |b|² - 2 Re⟨a, b⟩` the squares
of the differences `X_ι - Y_ι` sum to `∫₀¹∫ |X - Y|²`. For a measurable weight with
`|wt_ι(y)| ≤ B`, put `T_ι(U, X) = ∫₀¹∫ Re(i wt_ι ⟨U_ι, X_ι⟩)` (`weightedModeTerm`). The
inequality `|⟨a, b⟩| ≤ (t |a|² + |b|²/t)/2` gives
`|T_ι(U, X) - T_ι(U, Y)| ≤ (B/2)(t ∫ |U_ι|² + ∫ |X_ι - Y_ι|²/t)`. The sum over `ι` with
`t = ‖X - Y‖` gives `Σ_ι |T_ι(U, X) - T_ι(U, Y)| ≤ (B/2)(‖U‖² + 1) ‖X - Y‖`, where the norms are
those of `L²` over one period. So `X ↦ Σ_ι T_ι(U, X)` is continuous in that norm.

## Main results

* **definition** `Breakdown.Coercive.ModeL2Internal.IsSquareField`,
  `Breakdown.Coercive.ModeL2Internal.slab`: the class of fields, and Lebesgue measure on
  `[0, 1] × ℝ³`.
* **general lemma** `Breakdown.Coercive.ModeL2Internal.periodLIntegral_eq_slab`,
  `Breakdown.Coercive.ModeL2Internal.toReal_periodLIntegral`,
  `Breakdown.Coercive.ModeL2Internal.integrable_of_periodLIntegral`: the integral over one
  period as an integral on the slab, for measurable integrands.
* **all** `Breakdown.Coercive.ModeL2Internal.hasSum_cnormSq_modeVel`,
  `Breakdown.Coercive.ModeL2Internal.hasSum_cnormSq_modeVel_sub`: under `ModeSquareSumHolds`,
  for square fields, `Σ_ι ∫ |X_ι|² = ∫₀¹∫ |X|²` and `Σ_ι ∫ |X_ι - Y_ι|² = ∫₀¹∫ |X - Y|²`.
* **definition** `Breakdown.Coercive.ModeL2Internal.weightedModeTerm`: the number `T_ι(U, X)`
  above.
* **all** `Breakdown.Coercive.ModeL2Internal.weightedMode_bound`: under `ModeSquareSumHolds`,
  for measurable weights bounded by `B` and a square field `U` there is `K` such that for all
  square fields `X`, `Y` the terms `T_ι(U, X)` are summable and
  `Σ_ι |T_ι(U, X) - T_ι(U, Y)| ≤ K ‖X - Y‖`.
* **all** `Breakdown.Coercive.ModeL2Internal.weightedMode_tendsto`: if `∫₀¹∫ |X_n - Y|² → 0`
  then `Σ_ι T_ι(U, X_n) → Σ_ι T_ι(U, Y)`.
* **general lemma** `Breakdown.Coercive.ModeL2Internal.aestronglyMeasurable_modeVel`,
  `Breakdown.Coercive.ModeL2Internal.aestronglyMeasurable_modeGrad`: each component of a mode
  of a measurable field is a measurable function of `(σ, y)`.
* **general lemma** `Breakdown.Coercive.ModeL2Internal.quasiMeasurePreserving_shiftRot`: under the
  map `((σ, y), (τ, φ)) ↦ (σ + τ, R_φ y)` the preimage of a null set is a null set, for every
  s-finite measure on the parameters `(τ, φ)`.
* **general lemma** `Breakdown.Coercive.ModeL2Internal.isSquareField_of_continuous`: a continuous
  field of period one that vanishes for `|y| > R` is a square field.

There are 24 further lemmas: measurability, continuity of coordinates, and the pointwise
inequalities for the complex inner product `cdot`.

* **general lemma** `Breakdown.continuous_negSumSecondPartials`,
  `Breakdown.periodLIntegral_lt_top_of_two`,
  `Breakdown.Coercive.ModeL2Internal.periodLIntegral_add`, in the last section of the file: basic
  facts that several modules use. Each has its own docstring.

## Relations

The module imports `NavierStokes.Unforced.Cert.CoerciveRotation`. The proposition
`Breakdown.Coercive.ModeSquareSumHolds` is defined in
`NavierStokes.Unforced.Cert.CoerciveNodes` and proved in
`NavierStokes.Unforced.Cert.CoerciveSquareSum`. `IsSquareField` is used in 23 other modules,
among them `NavierStokes.Unforced.Cert.CoercivePairingSplit` and
`NavierStokes.Unforced.Cert.CoerciveDensityPassage`, and `slab` in 15. The sums over the modes
are used in `NavierStokes.Unforced.Cert.CoerciveSmoothPressure`. The limit lemma is used in
`NavierStokes.Unforced.Cert.CoerciveSmoothPiecePairingSplit`,
`NavierStokes.Unforced.Cert.ExtendedCoercivePairingSplit` and
`NavierStokes.Unforced.CertCell.ActuatorPairingGradient`.

## What stays open

The lemmas on sums take the Parseval identity `ModeSquareSumHolds` as a hypothesis; it is
proved in another module. Nothing else is assumed.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory

noncomputable section

namespace Breakdown

namespace Coercive

namespace ModeL2Internal

abbrev slab : Measure (ℝ × Space) := (volume.restrict (Set.Icc (0 : ℝ) 1)).prod (volume : Measure Space)

def IsSquareField (F : ℝ → Space → Space) : Prop :=
  AEStronglyMeasurable (fun z : ℝ × Space => F z.1 z.2) volume ∧ IsTimePeriodic F ∧
    periodLIntegral (fun σ y => ‖F σ y‖ ^ 2) < ⊤

theorem measurePreserving_shiftRot (τ φ : ℝ) :
    MeasurePreserving (fun z : ℝ × Space => (z.1 + τ, axialRot φ z.2)) volume volume := by
  obtain ⟨R, hRy⟩ := axialRotationHolds_proof.1 φ
  have h1 : MeasurePreserving (Prod.map (· + τ) R) ((volume : Measure ℝ).prod (volume : Measure Space))
      ((volume : Measure ℝ).prod (volume : Measure Space)) :=
    (measurePreserving_add_right (volume : Measure ℝ) τ).prod R.measurePreserving
  have h2 : (fun z : ℝ × Space => (z.1 + τ, axialRot φ z.2)) = Prod.map (· + τ) R := by
    funext z
    simp [Prod.map, hRy]
  rw [h2, Measure.volume_eq_prod]
  exact h1

/-- Under the map `((σ, y), (τ, φ)) ↦ (σ + τ, R_φ y)` the preimage of a null set is a null set, for
every s-finite measure on the parameters `(τ, φ)`. -/
theorem quasiMeasurePreserving_shiftRot (ν : Measure (ℝ × ℝ)) [SFinite ν] :
    QuasiMeasurePreserving
      (fun p : (ℝ × Space) × (ℝ × ℝ) => (p.1.1 + p.2.1, axialRot p.2.2 p.1.2))
      ((volume : Measure (ℝ × Space)).prod ν) volume := by
  have hpair : Continuous (fun p : (ℝ × Space) × (ℝ × ℝ) => (p.2.2, p.1.2)) :=
    continuous_snd.snd.prodMk continuous_fst.snd
  have hc : Continuous (fun p : (ℝ × Space) × (ℝ × ℝ) => axialRot p.2.2 p.1.2) := by
    have h := continuous_axialRot.comp hpair
    exact h
  have hm : Measurable (fun p : (ℝ × Space) × (ℝ × ℝ) => (p.1.1 + p.2.1, axialRot p.2.2 p.1.2)) :=
    ((continuous_fst.fst.add continuous_snd.fst).prodMk hc).measurable
  refine ⟨hm.aemeasurable, ?_⟩
  refine Measure.AbsolutelyContinuous.mk fun N hN h0 => ?_
  rw [Measure.map_apply hm hN, Measure.prod_apply_symm (hm hN)]
  have hz : ∀ b : ℝ × ℝ, (volume : Measure (ℝ × Space))
      ((fun x => (x, b)) ⁻¹' ((fun p : (ℝ × Space) × (ℝ × ℝ) =>
        (p.1.1 + p.2.1, axialRot p.2.2 p.1.2)) ⁻¹' N)) = 0 := fun b => by
    change (volume : Measure (ℝ × Space)) ((fun z : ℝ × Space => (z.1 + b.1, axialRot b.2 z.2)) ⁻¹' N) = 0
    rw [(measurePreserving_shiftRot b.1 b.2).measure_preimage hN.nullMeasurableSet, h0]
  simp [hz]

theorem quasiMeasurePreserving_shiftRot_nested :
    QuasiMeasurePreserving
      (fun p : ((ℝ × Space) × ℝ) × ℝ => (p.1.1.1 + p.1.2, axialRot p.2 p.1.1.2))
      (((volume : Measure (ℝ × Space)).prod volume).prod volume) volume :=
  (quasiMeasurePreserving_shiftRot ((volume : Measure ℝ).prod (volume : Measure ℝ))).comp
    (measurePreserving_prodAssoc (volume : Measure (ℝ × Space)) (volume : Measure ℝ)
      (volume : Measure ℝ)).quasiMeasurePreserving

theorem aestronglyMeasurable_comp_shiftRot_nested
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (c : ℝ → E → ℝ)
    (hc : Continuous (fun p : ℝ × E => c p.1 p.2)) (Y : ℝ → Space → E)
    (hY : AEStronglyMeasurable (fun z : ℝ × Space => Y z.1 z.2) volume) :
    AEStronglyMeasurable
      (fun p : ((ℝ × Space) × ℝ) × ℝ => c p.2 (Y (p.1.1.1 + p.1.2) (axialRot p.2 p.1.1.2)))
      (((volume : Measure (ℝ × Space)).prod volume).prod volume) := by
  have h1 := hY.comp_quasiMeasurePreserving quasiMeasurePreserving_shiftRot_nested
  have h2 : AEStronglyMeasurable (fun p : ((ℝ × Space) × ℝ) × ℝ => p.2)
      (((volume : Measure (ℝ × Space)).prod volume).prod volume) := continuous_snd.aestronglyMeasurable
  exact hc.comp_aestronglyMeasurable (h2.prodMk h1)

theorem aestronglyMeasurable_modeVel {X : ℝ → Space → Space}
    (hX : AEStronglyMeasurable (fun z : ℝ × Space => X z.1 z.2) volume) (ι : ℤ × ℤ) (i : Fin 3) :
    AEStronglyMeasurable (fun z : ℝ × Space => modeVel ι X z.1 z.2 i) volume := by
  have h := aestronglyMeasurable_modeAverage ι
    (fun p : ((ℝ × Space) × ℝ) × ℝ => axialRot (-p.2) (X (p.1.1.1 + p.1.2) (axialRot p.2 p.1.1.2)) i)
    (aestronglyMeasurable_comp_shiftRot_nested (fun φ e => axialRot (-φ) e i) (continuous_rotCoord i) X hX)
  exact h

theorem aestronglyMeasurable_modeGrad {G : ℝ → Space → (Space →L[ℝ] Space)}
    (hG : AEStronglyMeasurable (fun z : ℝ × Space => G z.1 z.2) volume) (ι : ℤ × ℤ) (ij : Fin 3 × Fin 3) :
    AEStronglyMeasurable (fun z : ℝ × Space => modeGrad ι G z.1 z.2 ij) volume := by
  have h := aestronglyMeasurable_modeAverage ι
    (fun p : ((ℝ × Space) × ℝ) × ℝ =>
      axialRot (-p.2) (G (p.1.1.1 + p.1.2) (axialRot p.2 p.1.1.2) (axialRot p.2 (unitVector ij.2))) ij.1)
    (aestronglyMeasurable_comp_shiftRot_nested
      (fun (φ : ℝ) (A : Space →L[ℝ] Space) => axialRot (-φ) (A (axialRot φ (unitVector ij.2))) ij.1)
      (continuous_rotGrad ij) G hG)
  exact h

theorem slab_ac : slab ≪ (volume : Measure (ℝ × Space)) := by
  rw [Measure.volume_eq_prod]
  exact Measure.AbsolutelyContinuous.prod (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)
    Measure.AbsolutelyContinuous.rfl

theorem slab_ae_mem : ∀ᵐ z ∂slab, z.1 ∈ Set.Icc (0 : ℝ) 1 := by
  rw [ae_iff]
  have e : {a : ℝ × Space | ¬ a.1 ∈ Set.Icc (0 : ℝ) 1} = (Set.Icc (0 : ℝ) 1)ᶜ ×ˢ Set.univ := by
    ext a
    simp
  rw [e, Measure.prod_prod, Measure.restrict_apply measurableSet_Icc.compl, Set.compl_inter_self,
    measure_empty, zero_mul]

theorem periodLIntegral_eq_slab (f : ℝ → Space → ℝ)
    (hf : AEStronglyMeasurable (fun z : ℝ × Space => f z.1 z.2) slab) :
    periodLIntegral f = ∫⁻ z, ENNReal.ofReal (f z.1 z.2) ∂slab := by
  have hm : AEMeasurable (fun z : ℝ × Space => ENNReal.ofReal (f z.1 z.2)) slab :=
    hf.aemeasurable.ennreal_ofReal
  unfold periodLIntegral
  rw [lintegral_prod _ hm]

theorem toReal_periodLIntegral (f : ℝ → Space → ℝ)
    (hf : AEStronglyMeasurable (fun z : ℝ × Space => f z.1 z.2) slab) (hnn : ∀ σ y, 0 ≤ f σ y) :
    (periodLIntegral f).toReal = ∫ z, f z.1 z.2 ∂slab := by
  rw [periodLIntegral_eq_slab f hf]
  exact (integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun (z : ℝ × Space) => hnn z.1 z.2) hf).symm

theorem integrable_of_periodLIntegral (f : ℝ → Space → ℝ)
    (hf : AEStronglyMeasurable (fun z : ℝ × Space => f z.1 z.2) slab) (hnn : ∀ σ y, 0 ≤ f σ y)
    (hfin : periodLIntegral f < ⊤) : Integrable (fun z : ℝ × Space => f z.1 z.2) slab := by
  rw [periodLIntegral_eq_slab f hf] at hfin
  exact (lintegral_ofReal_ne_top_iff_integrable hf (ae_of_all _ fun (z : ℝ × Space) => hnn z.1 z.2)).1 hfin.ne

theorem cdot_sub_right (a b c : Fin 3 → ℂ) : cdot a b - cdot a c = cdot a (b - c) := by
  unfold cdot
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.sub_apply, map_sub, mul_sub]

theorem cnormSq_sub (a b : Fin 3 → ℂ) :
    cnormSq (a - b) = cnormSq a + cnormSq b - 2 * (cdot a b).re := by
  unfold cnormSq cdot
  rw [Complex.re_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.sub_apply, Complex.sq_norm, Complex.normSq_sub]

theorem norm_cdot_le (a b : Fin 3 → ℂ) {t : ℝ} (ht : 0 < t) :
    ‖cdot a b‖ ≤ (t * cnormSq a + cnormSq b / t) / 2 := by
  unfold cdot cnormSq
  calc ‖∑ i, a i * (starRingEnd ℂ) (b i)‖ ≤ ∑ i, ‖a i * (starRingEnd ℂ) (b i)‖ := norm_sum_le _ _
    _ = ∑ i, ‖a i‖ * ‖b i‖ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [norm_mul, Complex.norm_conj]
    _ ≤ ∑ i, (t * ‖a i‖ ^ 2 + ‖b i‖ ^ 2 / t) / 2 :=
        Finset.sum_le_sum fun i _ => mul_le_mul_sq_add_div_two ht
    _ = (t * ∑ i, ‖a i‖ ^ 2 + (∑ i, ‖b i‖ ^ 2) / t) / 2 := by
        rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div]

theorem abs_re_weighted_le (w : ℝ) (a b : Fin 3 → ℂ) {t : ℝ} (ht : 0 < t) :
    |(Complex.I * (w : ℂ) * cdot a b).re| ≤ |w| * ((t * cnormSq a + cnormSq b / t) / 2) := by
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (norm_cdot_le a b ht) (abs_nonneg w)

theorem aestronglyMeasurable_cdot {μ : Measure (ℝ × Space)} {a b : ℝ × Space → Fin 3 → ℂ}
    (ha : ∀ i, AEStronglyMeasurable (fun z => a z i) μ) (hb : ∀ i, AEStronglyMeasurable (fun z => b z i) μ) :
    AEStronglyMeasurable (fun z => cdot (a z) (b z)) μ := by
  unfold cdot
  exact Finset.aestronglyMeasurable_fun_sum _
    (fun i _ => (ha i).mul (Complex.continuous_conj.comp_aestronglyMeasurable (hb i)))

theorem aestronglyMeasurable_cnormSq {μ : Measure (ℝ × Space)} {a : ℝ × Space → Fin 3 → ℂ}
    (ha : ∀ i, AEStronglyMeasurable (fun z => a z i) μ) :
    AEStronglyMeasurable (fun z => cnormSq (a z)) μ := by
  unfold cnormSq
  exact Finset.aestronglyMeasurable_fun_sum _ (fun i _ => (ha i).norm.pow 2)

theorem integrable_cnormSq_modeVel (hPars : ModeSquareSumHolds) {X : ℝ → Space → Space}
    (hX : IsSquareField X) (ι : ℤ × ℤ) :
    Integrable (fun z : ℝ × Space => cnormSq (modeVel ι X z.1 z.2)) slab := by
  have hP := hPars.1 X hX.1 hX.2.1 hX.2.2
  have hm : AEStronglyMeasurable (fun z : ℝ × Space => cnormSq (modeVel ι X z.1 z.2)) slab :=
    (aestronglyMeasurable_cnormSq (fun i => aestronglyMeasurable_modeVel hX.1 ι i)).mono_ac slab_ac
  have hle : periodLIntegral (fun σ y => cnormSq (modeVel ι X σ y)) ≤
      periodLIntegral (fun σ y => ‖X σ y‖ ^ 2) := by
    rw [hP]
    exact le_tsum (fun ι => periodLIntegral (fun σ y => cnormSq (modeVel ι X σ y))) ι
  exact integrable_of_periodLIntegral (fun σ y => cnormSq (modeVel ι X σ y)) hm
    (fun σ y => cnorm_nonneg _) (lt_of_le_of_lt hle hX.2.2)

theorem hasSum_cnormSq_modeVel (hPars : ModeSquareSumHolds) {X : ℝ → Space → Space}
    (hX : IsSquareField X) :
    HasSum (fun ι : ℤ × ℤ => ∫ z, cnormSq (modeVel ι X z.1 z.2) ∂slab)
      (periodLIntegral (fun σ y => ‖X σ y‖ ^ 2)).toReal := by
  have hP := hPars.1 X hX.1 hX.2.1 hX.2.2
  have hm : ∀ ι : ℤ × ℤ, AEStronglyMeasurable (fun z : ℝ × Space => cnormSq (modeVel ι X z.1 z.2)) slab :=
    fun ι => (aestronglyMeasurable_cnormSq (fun i => aestronglyMeasurable_modeVel hX.1 ι i)).mono_ac slab_ac
  have hP' : periodLIntegral (fun σ y => ‖X σ y‖ ^ 2) =
      ∑' ι : ℤ × ℤ, periodLIntegral (fun σ y => cnormSq (modeVel ι X σ y)) := hP
  have hA : ∀ ι : ℤ × ℤ, periodLIntegral (fun σ y => cnormSq (modeVel ι X σ y)) ≠ ⊤ := fun ι =>
    ne_top_of_le_ne_top hX.2.2.ne
      (hP' ▸ le_tsum (fun ι => periodLIntegral (fun σ y => cnormSq (modeVel ι X σ y))) ι)
  have hfun : (fun ι : ℤ × ℤ => ∫ z, cnormSq (modeVel ι X z.1 z.2) ∂slab) =
      fun ι => (periodLIntegral (fun σ y => cnormSq (modeVel ι X σ y))).toReal :=
    funext fun ι => (toReal_periodLIntegral (fun σ y => cnormSq (modeVel ι X σ y)) (hm ι)
      (fun σ y => cnorm_nonneg _)).symm
  rw [hfun, hP', ENNReal.tsum_toReal_eq hA]
  exact (ENNReal.summable_toReal (hP' ▸ hX.2.2.ne)).hasSum

theorem integrable_re_cdot_modeVel (hPars : ModeSquareSumHolds) {X Y : ℝ → Space → Space}
    (hX : IsSquareField X) (hY : IsSquareField Y) (ι : ℤ × ℤ) :
    Integrable (fun z : ℝ × Space => (cdot (modeVel ι X z.1 z.2) (modeVel ι Y z.1 z.2)).re) slab := by
  have hm : AEStronglyMeasurable (fun z : ℝ × Space => (cdot (modeVel ι X z.1 z.2) (modeVel ι Y z.1 z.2)).re)
      slab :=
    (Complex.continuous_re.comp_aestronglyMeasurable (aestronglyMeasurable_cdot
      (fun i => aestronglyMeasurable_modeVel hX.1 ι i) (fun i => aestronglyMeasurable_modeVel hY.1 ι i))).mono_ac
      slab_ac
  refine ((integrable_cnormSq_modeVel hPars hX ι).add (integrable_cnormSq_modeVel hPars hY ι)).mono' hm
    (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs]
  have h1 := (Complex.abs_re_le_norm (cdot (modeVel ι X z.1 z.2) (modeVel ι Y z.1 z.2))).trans
    (norm_cdot_le (modeVel ι X z.1 z.2) (modeVel ι Y z.1 z.2) one_pos)
  have h2 := cnorm_nonneg (modeVel ι X z.1 z.2)
  have h3 := cnorm_nonneg (modeVel ι Y z.1 z.2)
  simp only [one_mul, div_one] at h1
  show _ ≤ cnormSq (modeVel ι X z.1 z.2) + cnormSq (modeVel ι Y z.1 z.2)
  linarith

theorem integrable_cnormSq_modeVel_sub (hPars : ModeSquareSumHolds) {X Y : ℝ → Space → Space}
    (hX : IsSquareField X) (hY : IsSquareField Y) (ι : ℤ × ℤ) :
    Integrable (fun z : ℝ × Space => cnormSq (modeVel ι X z.1 z.2 - modeVel ι Y z.1 z.2)) slab := by
  refine (((integrable_cnormSq_modeVel hPars hX ι).add (integrable_cnormSq_modeVel hPars hY ι)).sub
    ((integrable_re_cdot_modeVel hPars hX hY ι).const_mul 2)).congr (ae_of_all _ fun z => ?_)
  exact (cnormSq_sub _ _).symm

theorem hasSum_cnormSq_modeVel_sub (hPars : ModeSquareSumHolds) {X Y : ℝ → Space → Space}
    (hX : IsSquareField X) (hY : IsSquareField Y) :
    HasSum (fun ι : ℤ × ℤ => ∫ z, cnormSq (modeVel ι X z.1 z.2 - modeVel ι Y z.1 z.2) ∂slab)
      (periodLIntegral (fun σ y => ‖X σ y - Y σ y‖ ^ 2)).toReal := by
  have hsX := hasSum_cnormSq_modeVel hPars hX
  have hsY := hasSum_cnormSq_modeVel hPars hY
  have hpol := hPars.2.2.2 X Y hX.1 hY.1 hX.2.1 hY.2.1 hX.2.2 hY.2.2
  have hterm : ∀ ι : ℤ × ℤ, ∫ z, cnormSq (modeVel ι X z.1 z.2 - modeVel ι Y z.1 z.2) ∂slab =
      (∫ z, cnormSq (modeVel ι X z.1 z.2) ∂slab) + (∫ z, cnormSq (modeVel ι Y z.1 z.2) ∂slab)
        - 2 * ∫ σ in Set.Icc (0 : ℝ) 1, ∫ y, (cdot (modeVel ι X σ y) (modeVel ι Y σ y)).re := by
    intro ι
    have hiX := integrable_cnormSq_modeVel hPars hX ι
    have hiY := integrable_cnormSq_modeVel hPars hY ι
    have hiR := integrable_re_cdot_modeVel hPars hX hY ι
    have e1 : ∫ σ in Set.Icc (0 : ℝ) 1, ∫ y, (cdot (modeVel ι X σ y) (modeVel ι Y σ y)).re =
        ∫ z, (cdot (modeVel ι X z.1 z.2) (modeVel ι Y z.1 z.2)).re ∂slab := (integral_prod _ hiR).symm
    have hS : Integrable (fun z : ℝ × Space => cnormSq (modeVel ι X z.1 z.2) + cnormSq (modeVel ι Y z.1 z.2))
        slab := hiX.add hiY
    rw [e1, ← integral_const_mul, ← integral_add hiX hiY, ← integral_sub hS (hiR.const_mul 2)]
    exact integral_congr_ae (ae_of_all _ fun z => cnormSq_sub _ _)
  have hmX : AEStronglyMeasurable (fun z : ℝ × Space => X z.1 z.2) slab := hX.1.mono_ac slab_ac
  have hmY : AEStronglyMeasurable (fun z : ℝ × Space => Y z.1 z.2) slab := hY.1.mono_ac slab_ac
  have hnX := integrable_of_periodLIntegral (fun σ y => ‖X σ y‖ ^ 2) (hmX.norm.pow 2)
    (fun _ _ => sq_nonneg _) hX.2.2
  have hnY := integrable_of_periodLIntegral (fun σ y => ‖Y σ y‖ ^ 2) (hmY.norm.pow 2)
    (fun _ _ => sq_nonneg _) hY.2.2
  have hin : Integrable (fun z : ℝ × Space => inner ℝ (X z.1 z.2) (Y z.1 z.2)) slab := by
    refine (hnX.add hnY).mono' (hmX.inner hmY) (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs]
    have h1 := abs_real_inner_le_norm (X z.1 z.2) (Y z.1 z.2)
    have h2 := norm_nonneg (X z.1 z.2)
    have h3 := norm_nonneg (Y z.1 z.2)
    show _ ≤ ‖X z.1 z.2‖ ^ 2 + ‖Y z.1 z.2‖ ^ 2
    nlinarith [sq_nonneg (‖X z.1 z.2‖ - ‖Y z.1 z.2‖)]
  have hval : (periodLIntegral (fun σ y => ‖X σ y - Y σ y‖ ^ 2)).toReal =
      (periodLIntegral (fun σ y => ‖X σ y‖ ^ 2)).toReal + (periodLIntegral (fun σ y => ‖Y σ y‖ ^ 2)).toReal
        - 2 * ∫ σ in Set.Icc (0 : ℝ) 1, ∫ y, inner ℝ (X σ y) (Y σ y) := by
    have e1 : ∫ σ in Set.Icc (0 : ℝ) 1, ∫ y, inner ℝ (X σ y) (Y σ y) =
        ∫ z, inner ℝ (X z.1 z.2) (Y z.1 z.2) ∂slab := (integral_prod _ hin).symm
    have hS : Integrable (fun z : ℝ × Space => ‖X z.1 z.2‖ ^ 2 + ‖Y z.1 z.2‖ ^ 2) slab := hnX.add hnY
    have hmD : AEStronglyMeasurable (fun z : ℝ × Space => ‖X z.1 z.2 - Y z.1 z.2‖ ^ 2) slab :=
      (hmX.sub hmY).norm.pow 2
    rw [e1, toReal_periodLIntegral (fun σ y => ‖X σ y - Y σ y‖ ^ 2) hmD (fun _ _ => sq_nonneg _),
      toReal_periodLIntegral (fun σ y => ‖X σ y‖ ^ 2) (hmX.norm.pow 2) (fun _ _ => sq_nonneg _),
      toReal_periodLIntegral (fun σ y => ‖Y σ y‖ ^ 2) (hmY.norm.pow 2) (fun _ _ => sq_nonneg _),
      ← integral_const_mul, ← integral_add hnX hnY, ← integral_sub hS (hin.const_mul 2)]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    show ‖X z.1 z.2 - Y z.1 z.2‖ ^ 2 = ‖X z.1 z.2‖ ^ 2 + ‖Y z.1 z.2‖ ^ 2 - 2 * inner ℝ (X z.1 z.2) (Y z.1 z.2)
    rw [norm_sub_sq_real]
    ring
  rw [funext hterm, hval]
  exact (hsX.add hsY).sub (hpol.mul_left 2)

/-- The number `T_ι(U, X) = ∫₀¹∫ Re(i wt_ι ⟨U_ι, X_ι⟩)` for weights `wt` and fields `U`, `X`, where
`U_ι` and `X_ι` are the modes `modeVel ι U` and `modeVel ι X`. -/
def weightedModeTerm (wt : ℤ × ℤ → Space → ℝ) (U X : ℝ → Space → Space) (ι : ℤ × ℤ) : ℝ :=
  ∫ σ in Set.Icc (0 : ℝ) 1, ∫ y, (Complex.I * (wt ι y : ℂ) * cdot (modeVel ι U σ y) (modeVel ι X σ y)).re

theorem integrable_weightedMode (hPars : ModeSquareSumHolds) (wt : ℤ × ℤ → Space → ℝ)
    (hwm : ∀ ι, Measurable (wt ι)) {B : ℝ} (hB : ∀ ι y, |wt ι y| ≤ B) {U X : ℝ → Space → Space}
    (hU : IsSquareField U) (hX : IsSquareField X) (ι : ℤ × ℤ) :
    Integrable (fun z : ℝ × Space =>
      (Complex.I * (wt ι z.2 : ℂ) * cdot (modeVel ι U z.1 z.2) (modeVel ι X z.1 z.2)).re) slab := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB ι 0)
  have hw : AEStronglyMeasurable (fun z : ℝ × Space => ((wt ι z.2 : ℝ) : ℂ)) slab :=
    (Complex.measurable_ofReal.comp ((hwm ι).comp measurable_snd)).aestronglyMeasurable
  have hc : AEStronglyMeasurable (fun z : ℝ × Space => cdot (modeVel ι U z.1 z.2) (modeVel ι X z.1 z.2)) slab :=
    (aestronglyMeasurable_cdot (fun i => aestronglyMeasurable_modeVel hU.1 ι i)
      (fun i => aestronglyMeasurable_modeVel hX.1 ι i)).mono_ac slab_ac
  have hm : AEStronglyMeasurable (fun z : ℝ × Space =>
      (Complex.I * (wt ι z.2 : ℂ) * cdot (modeVel ι U z.1 z.2) (modeVel ι X z.1 z.2)).re) slab :=
    Complex.continuous_re.comp_aestronglyMeasurable ((aestronglyMeasurable_const.mul hw).mul hc)
  refine (((integrable_cnormSq_modeVel hPars hU ι).add (integrable_cnormSq_modeVel hPars hX ι)).const_mul B).mono'
    hm (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs]
  have h1 := abs_re_weighted_le (wt ι z.2) (modeVel ι U z.1 z.2) (modeVel ι X z.1 z.2) one_pos
  have h2 := cnorm_nonneg (modeVel ι U z.1 z.2)
  have h3 := cnorm_nonneg (modeVel ι X z.1 z.2)
  simp only [one_mul, div_one] at h1
  show _ ≤ B * (cnormSq (modeVel ι U z.1 z.2) + cnormSq (modeVel ι X z.1 z.2))
  have h4 : |wt ι z.2| * ((cnormSq (modeVel ι U z.1 z.2) + cnormSq (modeVel ι X z.1 z.2)) / 2) ≤
      B * (cnormSq (modeVel ι U z.1 z.2) + cnormSq (modeVel ι X z.1 z.2)) :=
    mul_le_mul (hB ι z.2) (by linarith) (by positivity) hB0
  linarith

theorem weightedModeTerm_eq (hPars : ModeSquareSumHolds) (wt : ℤ × ℤ → Space → ℝ)
    (hwm : ∀ ι, Measurable (wt ι)) {B : ℝ} (hB : ∀ ι y, |wt ι y| ≤ B) {U X : ℝ → Space → Space}
    (hU : IsSquareField U) (hX : IsSquareField X) (ι : ℤ × ℤ) :
    weightedModeTerm wt U X ι = ∫ z, (Complex.I * (wt ι z.2 : ℂ)
      * cdot (modeVel ι U z.1 z.2) (modeVel ι X z.1 z.2)).re ∂slab :=
  (integral_prod _ (integrable_weightedMode hPars wt hwm hB hU hX ι)).symm

theorem weightedModeTerm_sub_le (hPars : ModeSquareSumHolds) (wt : ℤ × ℤ → Space → ℝ)
    (hwm : ∀ ι, Measurable (wt ι)) {B : ℝ} (hB : ∀ ι y, |wt ι y| ≤ B) {U X Y : ℝ → Space → Space}
    (hU : IsSquareField U) (hX : IsSquareField X) (hY : IsSquareField Y) (ι : ℤ × ℤ) {t : ℝ} (ht : 0 < t) :
    |weightedModeTerm wt U X ι - weightedModeTerm wt U Y ι| ≤
      B / 2 * (t * ∫ z, cnormSq (modeVel ι U z.1 z.2) ∂slab
        + (∫ z, cnormSq (modeVel ι X z.1 z.2 - modeVel ι Y z.1 z.2) ∂slab) / t) := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB ι 0)
  have hiU := integrable_cnormSq_modeVel hPars hU ι
  have hiD := integrable_cnormSq_modeVel_sub hPars hX hY ι
  have hiX := integrable_weightedMode hPars wt hwm hB hU hX ι
  have hiY := integrable_weightedMode hPars wt hwm hB hU hY ι
  have hg : Integrable (fun z : ℝ × Space => B / 2 * (t * cnormSq (modeVel ι U z.1 z.2)
      + cnormSq (modeVel ι X z.1 z.2 - modeVel ι Y z.1 z.2) / t)) slab :=
    ((hiU.const_mul t).add (hiD.div_const t)).const_mul (B / 2)
  rw [weightedModeTerm_eq hPars wt hwm hB hU hX, weightedModeTerm_eq hPars wt hwm hB hU hY,
    ← integral_sub hiX hiY]
  refine (abs_integral_le_integral_abs).trans ?_
  have hle : ∫ z, |(Complex.I * (wt ι z.2 : ℂ) * cdot (modeVel ι U z.1 z.2) (modeVel ι X z.1 z.2)).re
      - (Complex.I * (wt ι z.2 : ℂ) * cdot (modeVel ι U z.1 z.2) (modeVel ι Y z.1 z.2)).re| ∂slab ≤
      ∫ z, B / 2 * (t * cnormSq (modeVel ι U z.1 z.2)
        + cnormSq (modeVel ι X z.1 z.2 - modeVel ι Y z.1 z.2) / t) ∂slab := by
    refine integral_mono (hiX.sub hiY).abs hg fun z => ?_
    dsimp only
    rw [← Complex.sub_re, ← mul_sub, cdot_sub_right]
    have h1 := abs_re_weighted_le (wt ι z.2) (modeVel ι U z.1 z.2) (modeVel ι X z.1 z.2 - modeVel ι Y z.1 z.2) ht
    have h2 := cnorm_nonneg (modeVel ι U z.1 z.2)
    have h3 := cnorm_nonneg (modeVel ι X z.1 z.2 - modeVel ι Y z.1 z.2)
    have h4 : 0 ≤ (t * cnormSq (modeVel ι U z.1 z.2) + cnormSq (modeVel ι X z.1 z.2 - modeVel ι Y z.1 z.2) / t) / 2 :=
      by positivity
    have h5 := mul_le_mul_of_nonneg_right (hB ι z.2) h4
    calc _ ≤ _ := h1
      _ ≤ _ := h5
      _ = _ := by ring
  refine hle.trans (le_of_eq ?_)
  rw [integral_const_mul, integral_add (hiU.const_mul t) (hiD.div_const t), integral_const_mul, integral_div]

/-- If `ModeSquareSumHolds` holds, the terms `T_ι(U, X) = weightedModeTerm wt U X ι` are summable
over `ι` and Lipschitz in `X`. For measurable weights `wt` bounded by `B` and a square field `U`
there is `K` with `Σ_ι |T_ι(U, X) - T_ι(U, Y)| ≤ K ‖X - Y‖` for all square fields `X`, `Y`. Here
`‖X - Y‖` is the `L²` norm over a period, `√(∫₀¹ ∫ |X - Y|²)`. -/
theorem weightedMode_bound (hPars : ModeSquareSumHolds) (wt : ℤ × ℤ → Space → ℝ)
    (hwm : ∀ ι, Measurable (wt ι)) {B : ℝ} (hB : ∀ ι y, |wt ι y| ≤ B) {U : ℝ → Space → Space}
    (hU : IsSquareField U) :
    ∃ K, ∀ X Y : ℝ → Space → Space, IsSquareField X → IsSquareField Y →
      Summable (fun ι => weightedModeTerm wt U X ι) ∧
      Summable (fun ι => |weightedModeTerm wt U X ι - weightedModeTerm wt U Y ι|) ∧
      ∑' ι, |weightedModeTerm wt U X ι - weightedModeTerm wt U Y ι|
        ≤ K * Real.sqrt (periodLIntegral (fun σ y => ‖X σ y - Y σ y‖ ^ 2)).toReal := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB (0, 0) 0)
  set u := (periodLIntegral (fun σ y => ‖U σ y‖ ^ 2)).toReal with hu
  have hu0 : 0 ≤ u := ENNReal.toReal_nonneg
  refine ⟨B / 2 * (u + 1), fun X Y hX hY => ?_⟩
  have hAU := hasSum_cnormSq_modeVel hPars hU
  have hAX := hasSum_cnormSq_modeVel hPars hX
  have hD := hasSum_cnormSq_modeVel_sub hPars hX hY
  set d := (periodLIntegral (fun σ y => ‖X σ y - Y σ y‖ ^ 2)).toReal with hd
  have hd0 : 0 ≤ d := ENNReal.toReal_nonneg
  have hsum1 : Summable (fun ι => weightedModeTerm wt U X ι) := by
    refine Summable.of_norm_bounded (((hAU.summable).add (hAX.summable)).mul_left B) fun ι => ?_
    rw [Real.norm_eq_abs, weightedModeTerm_eq hPars wt hwm hB hU hX]
    have hiU := integrable_cnormSq_modeVel hPars hU ι
    have hiX := integrable_cnormSq_modeVel hPars hX ι
    refine (abs_integral_le_integral_abs).trans ?_
    rw [← integral_add hiU hiX, ← integral_const_mul]
    refine integral_mono (integrable_weightedMode hPars wt hwm hB hU hX ι).abs
      ((hiU.add hiX).const_mul B) fun z => ?_
    have h1 := abs_re_weighted_le (wt ι z.2) (modeVel ι U z.1 z.2) (modeVel ι X z.1 z.2) one_pos
    have h2 := cnorm_nonneg (modeVel ι U z.1 z.2)
    have h3 := cnorm_nonneg (modeVel ι X z.1 z.2)
    simp only [one_mul, div_one] at h1
    have h4 : |wt ι z.2| * ((cnormSq (modeVel ι U z.1 z.2) + cnormSq (modeVel ι X z.1 z.2)) / 2) ≤
        B * (cnormSq (modeVel ι U z.1 z.2) + cnormSq (modeVel ι X z.1 z.2)) :=
      mul_le_mul (hB ι z.2) (by linarith) (by positivity) hB0
    show _ ≤ B * (cnormSq (modeVel ι U z.1 z.2) + cnormSq (modeVel ι X z.1 z.2))
    linarith
  have hg : ∀ t : ℝ, 0 < t → HasSum (fun ι => B / 2 * (t * ∫ z, cnormSq (modeVel ι U z.1 z.2) ∂slab
      + (∫ z, cnormSq (modeVel ι X z.1 z.2 - modeVel ι Y z.1 z.2) ∂slab) / t)) (B / 2 * (t * u + d / t)) :=
    fun t _ => ((hAU.mul_left t).add (hD.div_const t)).mul_left (B / 2)
  have hsum2 : Summable (fun ι => |weightedModeTerm wt U X ι - weightedModeTerm wt U Y ι|) :=
    Summable.of_nonneg_of_le (fun ι => abs_nonneg _)
      (fun ι => weightedModeTerm_sub_le hPars wt hwm hB hU hX hY ι one_pos) (hg 1 one_pos).summable
  have hbnd : ∀ t : ℝ, 0 < t → ∑' ι, |weightedModeTerm wt U X ι - weightedModeTerm wt U Y ι| ≤
      B / 2 * (t * u + d / t) := fun t ht =>
    hasSum_le (fun ι => weightedModeTerm_sub_le hPars wt hwm hB hU hX hY ι ht) hsum2.hasSum (hg t ht)
  refine ⟨hsum1, hsum2, ?_⟩
  set S := ∑' ι, |weightedModeTerm wt U X ι - weightedModeTerm wt U Y ι| with hS
  rcases hd0.eq_or_lt with h0 | hpos
  · rw [← h0, Real.sqrt_zero, mul_zero]
    by_contra hneg'
    have hneg : 0 < S := lt_of_not_ge hneg'
    have hc : 0 < B / 2 * u + 1 := by positivity
    have ht : 0 < S / (B / 2 * u + 1) := div_pos hneg hc
    have h1 := hbnd _ ht
    rw [← h0, zero_div, add_zero] at h1
    have h2 : (B / 2 * u + 1) * (S / (B / 2 * u + 1)) = S := mul_div_cancel₀ _ hc.ne'
    nlinarith
  · have hs : 0 < Real.sqrt d := Real.sqrt_pos.2 hpos
    have h1 := hbnd _ hs
    rw [Real.div_sqrt] at h1
    calc S ≤ _ := h1
      _ = B / 2 * (u + 1) * Real.sqrt d := by ring

/-- If `ModeSquareSumHolds` holds and `∫₀¹∫ |X_n - Y|² → 0`, then `Σ_ι T_ι(U, X_n) → Σ_ι T_ι(U, Y)`,
with `T_ι(U, X) = weightedModeTerm wt U X ι`. Here `U`, `Y` and the `X_n` are square fields, and the
weights `wt` are measurable and bounded. -/
theorem weightedMode_tendsto (hPars : ModeSquareSumHolds) (wt : ℤ × ℤ → Space → ℝ)
    (hwm : ∀ ι, Measurable (wt ι)) {B : ℝ} (hB : ∀ ι y, |wt ι y| ≤ B) {U Y : ℝ → Space → Space}
    (hU : IsSquareField U) (hY : IsSquareField Y) {X : ℕ → ℝ → Space → Space}
    (hX : ∀ n, IsSquareField (X n))
    (hlim : Filter.Tendsto (fun n => periodLIntegral (fun σ y => ‖X n σ y - Y σ y‖ ^ 2)) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n => ∑' ι, weightedModeTerm wt U (X n) ι) Filter.atTop
      (nhds (∑' ι, weightedModeTerm wt U Y ι)) := by
  obtain ⟨K, hK⟩ := weightedMode_bound hPars wt hwm hB hU
  have h0 : Filter.Tendsto (fun n => (periodLIntegral (fun σ y => ‖X n σ y - Y σ y‖ ^ 2)).toReal)
      Filter.atTop (nhds 0) := by
    have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim
    rw [ENNReal.toReal_zero] at h
    exact h
  have hd : Filter.Tendsto (fun n => Real.sqrt (periodLIntegral (fun σ y => ‖X n σ y - Y σ y‖ ^ 2)).toReal)
      Filter.atTop (nhds 0) := by
    have h := (Real.continuous_sqrt.tendsto 0).comp h0
    rw [Real.sqrt_zero] at h
    exact h
  have hKd : Filter.Tendsto (fun n => K * Real.sqrt (periodLIntegral (fun σ y => ‖X n σ y - Y σ y‖ ^ 2)).toReal)
      Filter.atTop (nhds 0) := by
    have h := hd.const_mul K
    rw [mul_zero] at h
    exact h
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hKd
  obtain ⟨h1, h2, h3⟩ := hK (X n) Y (hX n) hY
  obtain ⟨h1', -, -⟩ := hK Y Y hY hY
  rw [← h1.tsum_sub h1']
  refine (norm_tsum_le_tsum_norm ?_).trans ?_
  · simpa only [Real.norm_eq_abs] using h2
  · simpa only [Real.norm_eq_abs] using h3

/-- A continuous field of period one that vanishes for `|y| > R` is a square field. -/
theorem isSquareField_of_continuous {X : ℝ → Space → Space}
    (hc : Continuous (fun z : ℝ × Space => X z.1 z.2)) (hp : IsTimePeriodic X)
    (hs : ∃ R, ∀ σ y, R < ‖y‖ → X σ y = 0) : IsSquareField X := by
  refine ⟨hc.aestronglyMeasurable, hp, ?_⟩
  obtain ⟨R, hR⟩ := hs
  have hK : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : Space) R) :=
    isCompact_Icc.prod (isCompact_closedBall _ _)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  have hKm : MeasurableSet (Set.Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : Space) R) :=
    measurableSet_Icc.prod Metric.isClosed_closedBall.measurableSet
  have hm : AEStronglyMeasurable (fun z : ℝ × Space => ‖X z.1 z.2‖ ^ 2) slab :=
    (hc.aestronglyMeasurable.norm.pow 2).mono_ac slab_ac
  rw [periodLIntegral_eq_slab (fun σ y => ‖X σ y‖ ^ 2) hm]
  have hfin : slab (Set.Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : Space) R) < ⊤ := by
    rw [Measure.prod_prod, Measure.restrict_apply measurableSet_Icc, Set.inter_self, Real.volume_Icc]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (isCompact_closedBall _ _).measure_lt_top
  calc ∫⁻ z, ENNReal.ofReal (‖X z.1 z.2‖ ^ 2) ∂slab
      ≤ ∫⁻ z, (Set.Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : Space) R).indicator
          (fun _ => ENNReal.ofReal (C ^ 2)) z ∂slab := by
        refine lintegral_mono_ae ?_
        filter_upwards [slab_ae_mem] with z hz
        by_cases hy : ‖z.2‖ ≤ R
        · have hzK : z ∈ Set.Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : Space) R :=
            ⟨hz, by rw [Metric.mem_closedBall, dist_zero_right]; exact hy⟩
          rw [Set.indicator_of_mem hzK]
          refine ENNReal.ofReal_le_ofReal ?_
          have h := hC z hzK
          have h0 := norm_nonneg (X z.1 z.2)
          nlinarith
        · rw [hR z.1 z.2 (lt_of_not_ge hy), norm_zero]
          simp
    _ = ENNReal.ofReal (C ^ 2) * slab (Set.Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : Space) R) :=
        lintegral_indicator_const hKm _
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin

end ModeL2Internal

end Coercive

end Breakdown

/-! ### Lemmas shared by several modules -/

namespace Breakdown.Coercive.ModeL2Internal

open MeasureTheory in
open scoped ContDiff ENNReal in
/-- Let `a, b : ℝ → ℝ³ → ℝ` be nonnegative, with `(σ, y) ↦ a σ y` and `(σ, y) ↦ b σ y` almost
everywhere strongly measurable on `ℝ × ℝ³`. Then
`periodLIntegral (fun σ y => a σ y + b σ y) = periodLIntegral a + periodLIntegral b`. Both sides
are lower integrals over the slab `[0, 1] × ℝ³`, and the lower integral is additive. -/
theorem periodLIntegral_add {a b : ℝ → Space → ℝ} (ha0 : ∀ σ y, 0 ≤ a σ y) (hb0 : ∀ σ y, 0 ≤ b σ y)
    (ma : AEStronglyMeasurable (fun z : ℝ × Space => a z.1 z.2) volume)
    (mb : AEStronglyMeasurable (fun z : ℝ × Space => b z.1 z.2) volume) :
    periodLIntegral (fun σ y => a σ y + b σ y) = periodLIntegral a + periodLIntegral b := by
  rw [periodLIntegral_eq_slab (fun σ y => a σ y + b σ y)
      ((ma.add mb).mono_ac slab_ac),
    periodLIntegral_eq_slab a (ma.mono_ac slab_ac),
    periodLIntegral_eq_slab b (mb.mono_ac slab_ac)]
  simp_rw [ENNReal.ofReal_add (ha0 _ _) (hb0 _ _)]
  exact lintegral_add_left' (ma.mono_ac slab_ac).aemeasurable.ennreal_ofReal _

end Breakdown.Coercive.ModeL2Internal

namespace Breakdown

open MeasureTheory in
open scoped ContDiff ENNReal in
/-- Let `a, b : ℝ → ℝ³ → ℝ` be nonnegative and almost everywhere strongly measurable on `ℝ × ℝ³`,
with `periodLIntegral a < ⊤` and `periodLIntegral b < ⊤`. If `f σ y ≤ 2 * a σ y + 2 * b σ y` for
all `σ` and `y`, then `periodLIntegral f < ⊤`. By monotonicity and additivity of
`periodLIntegral`. -/
theorem periodLIntegral_lt_top_of_two {f a b : ℝ → Space → ℝ} (hf : ∀ σ y, f σ y ≤ 2 * a σ y + 2 * b σ y)
    (ha0 : ∀ σ y, 0 ≤ a σ y) (hb0 : ∀ σ y, 0 ≤ b σ y)
    (ma : AEStronglyMeasurable (fun z : ℝ × Space => a z.1 z.2) volume)
    (mb : AEStronglyMeasurable (fun z : ℝ × Space => b z.1 z.2) volume)
    (ha : periodLIntegral a < ⊤) (hb : periodLIntegral b < ⊤) : periodLIntegral f < ⊤ := by
  refine lt_of_le_of_lt (periodLIntegral_mono hf) ?_
  rw [Coercive.ModeL2Internal.periodLIntegral_add (fun σ y => mul_nonneg zero_le_two (ha0 σ y))
      (fun σ y => mul_nonneg zero_le_two (hb0 σ y)) (aestronglyMeasurable_const.mul ma)
      (aestronglyMeasurable_const.mul mb),
    periodLIntegral_const_mul zero_le_two, periodLIntegral_const_mul zero_le_two]
  exact ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top ha,
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top hb⟩

end Breakdown

/-! ### Lemmas shared by several modules -/

namespace Breakdown

open MeasureTheory in
open scoped ContDiff ENNReal in
/-- For a smooth perturbation `v` with period `P`, the field `(σ, y) ↦ negSumSecondPartials v σ y`,
minus the sum of the second partial derivatives of `v`, is continuous on `ℝ × ℝ³`. -/
theorem continuous_negSumSecondPartials (P : ℝ) (v : ℝ → Breakdown.Space → Breakdown.Space) (hv : Coercive.IsSmoothPerturbation P v) :
    Continuous (fun z : ℝ × Breakdown.Space => negSumSecondPartials v z.1 z.2) := by
  have h2 : Continuous (fun z : ℝ × Breakdown.Space => fderiv ℝ (fun x => fderiv ℝ (v z.1) x) z.2) :=
    (contDiff_fderiv_slice (n := 0) (V := fun s x => fderiv ℝ (v s) x)
      (contDiff_fderiv_slice (n := ∞) hv.smooth (by simp)) (by simp)).continuous
  unfold negSumSecondPartials secondDerivField
  exact (secondDerivTrace_continuous.comp h2).neg

end Breakdown
