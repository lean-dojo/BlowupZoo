/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Cert.ExtendedCoerciveStatement
public import NavierStokes.Unforced.Cert.CoercivePieceAbsorb

/-!
# A measurable lower envelope for the supremum of the vorticity gradient

A bounded function `c ≥ 0` on `ℝ³` has a measurable lower envelope `c'` with `0 ≤ c' ≤ c` such that
the lower integral of the positive part of `(c - c') g` is zero for every measurable `g`.
`Breakdown.CoerciveWeak.Internal.PieceDensity.exists_lower_envelope` proves it, and it is needed for
`vortGradSupWith HW`, a supremum over times and rotations that need not be measurable. That supremum
is bounded: `‖vortGradMap A‖ ≤ 81 * ‖A‖`
(`Breakdown.CoerciveWeak.Internal.PieceDensity.norm_vortGradMap_le`) gives
`vortGradSupWith HW y ≤ 81 * |D|` for a model with constant `D`.
`Breakdown.CoerciveWeak.pieceDensitySmoothWeakHolds_of` uses the envelope.

## Motivation

The block term of a vorticity piece has the coefficient `vortGradSupWith HW`, the supremum
over times and rotations of the norm of the gradient of the vorticity of the model. With a
weak second derivative this function need not be measurable. This module gives a measurable
function below it that yields the same integrals, and the bounds that make the supremum
finite. It serves the density inequality for smooth perturbations in the coercive estimate of
an extended certificate (question `unforced`).

## The idea

Let `c` be a bounded nonnegative function on `ℝ³` and `q > 0` an integrable weight. Take a
measurable `e ≤ c q` with the same lower integral as `c q` and put `c' = e/q`. Then `c'` is
measurable, `0 ≤ c' ≤ c`, and every measurable `h ≤ c` is at most `c'` almost everywhere. It
follows that the lower integral of the positive part of `(c - c') g` is zero for every
measurable `g`, on `ℝ³` and then on a period of space-time. The supremum is finite because
the map `vortGradMap`, which sends a second derivative to the gradient of the vorticity, has
norm at most `81` times the norm of its argument, and `‖HW‖ ≤ D`.

## Main results

* **general lemma** `Breakdown.CoerciveWeak.Internal.PieceDensity.exists_lower_envelope`: for every
  `c` on `ℝ³` with `0 ≤ c ≤ B` there is a measurable `c'` with `0 ≤ c' ≤ c` such that the
  lower integral of the positive part of `(c - c') g` is zero for every measurable `g`.
* **general lemma** `Breakdown.CoerciveWeak.Internal.PieceDensity.lintegral_iter_envelope_eq_zero`:
  for such `c`, `c'` and a function `g` of `(σ, y)` that is measurable up to a null set on a
  period, the iterated integral of the positive part of `(c - c') g` is zero.
* **general lemma** `Breakdown.CoerciveWeak.Internal.PieceDensity.lower_envelope_le_ae`: the step
  that shows `h ≤ c'` almost everywhere for a measurable `h ≤ c`.
* **all** `Breakdown.CoerciveWeak.Internal.PieceDensity.norm_vortGradMap_le`: for every
  bilinear map `A` on `ℝ³`, `‖vortGradMap A‖ ≤ 81 ‖A‖`.
* **all** `Breakdown.CoerciveWeak.Internal.PieceDensity.vortGradSupWith_le`: for a model with
  weak second derivative and constant `D`, `vortGradSupWith HW y ≤ 81 |D|` for every `y`.

And 3 further lemmas on the alternating symbol, the unit vectors and the entries of
`vortGrad`.

## Relations

The module uses `Breakdown.CoerciveWeak.vortGradSupWith` and
`Breakdown.CoerciveWeak.vortGradMap` of `NavierStokes.Unforced.Cert.ExtendedCoerciveDefs` and
the measure on a period from `NavierStokes.Unforced.Cert.CoercivePieceAbsorb`. The envelope is
used by `NavierStokes.Unforced.Cert.ExtendedCoercivePieceDensity`, the norm bounds by
`NavierStokes.Unforced.Cert.ExtendedCoercivePieceDensityPassage`,
`NavierStokes.Unforced.Cert.ExtendedCoercivePieceEps` and
`NavierStokes.Unforced.Cert.ExtendedCoercivePieceEpsSymbolBound`. The module
`NavierStokes.Unforced.Cert.ExtendedCoerciveMinorant` has a construction of the same kind on a
general measure space.

## What stays open

Nothing: the envelope lemmas hold for every bounded nonnegative function on `ℝ³`, and the norm
bounds for every bilinear map.
-/

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory

noncomputable section

namespace Breakdown

namespace CoerciveWeak

namespace Internal.PieceDensity

/-- Every measurable `h ≤ c` has `h ≤ c'` almost everywhere, if the lower integrals of `c q` and
`c' q` over `ℝ³` are equal and finite. Here `0 ≤ c' ≤ c`, and `c'` and `q > 0` are measurable. -/
theorem lower_envelope_le_ae {c c' q : Space → ℝ} {e : Space → ℝ≥0∞} (hc'm : Measurable c')
    (hq : Measurable q) (hq0 : ∀ y, 0 < q y) (hc' : ∀ y, c' y ≤ c y) (hc'0 : ∀ y, 0 ≤ c' y)
    (hee : ∀ y, e y = ENNReal.ofReal (c' y * q y))
    (hint : ∫⁻ y, ENNReal.ofReal (c y * q y) = ∫⁻ y, e y)
    (hfin : ∫⁻ y, e y ≠ ⊤) {h : Space → ℝ} (hh : Measurable h) (hhc : ∀ y, h y ≤ c y) :
    ∀ᵐ y ∂(volume : Measure Space), h y ≤ c' y := by
  set e' : Space → ℝ≥0∞ := fun y => ENNReal.ofReal (max (h y) (c' y) * q y) with he'
  have he'm : Measurable e' :=
    ENNReal.measurable_ofReal.comp ((hh.max hc'm).mul hq)
  have hle : e ≤ᵐ[volume] e' := Filter.Eventually.of_forall fun y => by
    rw [hee y]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right _ _) (hq0 y).le)
  have hle2 : ∫⁻ y, e' y ≤ ∫⁻ y, e y := by
    rw [← hint]
    exact lintegral_mono fun y => ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (max_le (hhc y) (hc' y)) (hq0 y).le)
  have hae := ae_eq_of_ae_le_of_lintegral_le hle hfin he'm.aemeasurable hle2
  filter_upwards [hae] with y hy
  rw [hee y, he'] at hy
  have hmax : max (h y) (c' y) ≥ c' y := le_max_right _ _
  have h0 : 0 ≤ c' y * q y := mul_nonneg (hc'0 y) (hq0 y).le
  have h1 : 0 ≤ max (h y) (c' y) * q y :=
    h0.trans (mul_le_mul_of_nonneg_right hmax (hq0 y).le)
  have h2 := (ENNReal.ofReal_eq_ofReal_iff h0 h1).1 hy
  have h3 : c' y = max (h y) (c' y) := mul_right_cancel₀ (hq0 y).ne' h2
  rw [h3]
  exact le_max_left _ _

/-- For every `c` on `ℝ³` with `0 ≤ c ≤ B` there is a measurable `c'` with `0 ≤ c' ≤ c` and the
following property. For every measurable `g`, the lower integral of the positive part of
`(c - c') g` is zero. -/
theorem exists_lower_envelope {c : Space → ℝ} (h0 : ∀ y, 0 ≤ c y) {B : ℝ} (hB : ∀ y, c y ≤ B) :
    ∃ c' : Space → ℝ, Measurable c' ∧ (∀ y, 0 ≤ c' y) ∧ (∀ y, c' y ≤ c y) ∧
      ∀ g : Space → ℝ, Measurable g → ∫⁻ y, ENNReal.ofReal ((c y - c' y) * g y) = 0 := by
  set q : Space → ℝ := fun y => (1 + ‖y‖) ^ (-(4 : ℝ)) with hqdef
  have hq0 : ∀ y, 0 < q y := fun y => Real.rpow_pos_of_pos (by positivity) _
  have hqm : Measurable q := (measurable_const.add measurable_norm).pow_const _
  have hqi : Integrable q (volume : Measure Space) := by
    refine integrable_one_add_norm ?_
    rw [finrank_euclideanSpace_fin]
    norm_num
  have hB0 : 0 ≤ B := (h0 0).trans (hB 0)
  obtain ⟨e, hem, heF, hint⟩ := exists_measurable_le_lintegral_eq (volume : Measure Space)
    (fun y => ENNReal.ofReal (c y * q y))
  have hFfin : ∫⁻ y, ENNReal.ofReal (c y * q y) < ⊤ := by
    refine lt_of_le_of_lt (lintegral_mono fun y => ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (hB y) (hq0 y).le)) ?_
    exact (hqi.const_mul B).lintegral_lt_top
  have hfin : ∫⁻ y, e y ≠ ⊤ := by
    rw [← hint]
    exact hFfin.ne
  have heT : ∀ y, e y ≠ ⊤ := fun y => ne_top_of_le_ne_top ENNReal.ofReal_ne_top (heF y)
  have heR : ∀ y, (e y).toReal ≤ c y * q y := fun y =>
    ENNReal.toReal_le_of_le_ofReal (mul_nonneg (h0 y) (hq0 y).le) (heF y)
  set c' : Space → ℝ := fun y => (e y).toReal / q y with hc'def
  have hc'm : Measurable c' := hem.ennreal_toReal.div hqm
  have hc'0 : ∀ y, 0 ≤ c' y := fun y => div_nonneg ENNReal.toReal_nonneg (hq0 y).le
  have hc'c : ∀ y, c' y ≤ c y := fun y => by
    show (e y).toReal / q y ≤ c y
    rw [div_le_iff₀ (hq0 y)]
    exact heR y
  have hee : ∀ y, e y = ENNReal.ofReal (c' y * q y) := fun y => by
    show e y = ENNReal.ofReal ((e y).toReal / q y * q y)
    rw [div_mul_cancel₀ _ (hq0 y).ne', ENNReal.ofReal_toReal (heT y)]
  have key := fun (h : Space → ℝ) (hh : Measurable h) (hhc : ∀ y, h y ≤ c y) =>
    lower_envelope_le_ae hc'm hqm hq0 hc'c hc'0 hee hint hfin hh hhc
  refine ⟨c', hc'm, hc'0, hc'c, fun g hg => ?_⟩
  obtain ⟨k, hkm, hkF, hkint⟩ := exists_measurable_le_lintegral_eq (volume : Measure Space)
    (fun y => ENNReal.ofReal ((c y - c' y) * g y))
  rw [hkint]
  have hkT : ∀ y, k y ≠ ⊤ := fun y => ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hkF y)
  set hfun : Space → ℝ := fun y => if 0 < g y then c' y + (k y).toReal / g y else c' y with hfdef
  have hfm : Measurable hfun :=
    Measurable.ite (measurableSet_lt measurable_const hg) (hc'm.add (hkm.ennreal_toReal.div hg)) hc'm
  have hfc : ∀ y, hfun y ≤ c y := fun y => by
    simp only [hfdef]
    split_ifs with hgy
    · have h1 : (k y).toReal ≤ (c y - c' y) * g y :=
        ENNReal.toReal_le_of_le_ofReal (mul_nonneg (sub_nonneg.2 (hc'c y)) hgy.le) (hkF y)
      have h2 : (k y).toReal / g y ≤ c y - c' y := by
        rw [div_le_iff₀ hgy]
        exact h1
      linarith
    · exact hc'c y
  have hae := key hfun hfm hfc
  have hk0 : k =ᵐ[volume] 0 := by
    filter_upwards [hae] with y hy
    simp only [hfdef] at hy
    show k y = 0
    split_ifs at hy with hgy
    · have h1 : (k y).toReal / g y ≤ 0 := by linarith
      have h2 : (k y).toReal ≤ 0 := by
        rwa [div_le_iff₀ hgy, zero_mul] at h1
      have h3 : (k y).toReal = 0 := le_antisymm h2 ENNReal.toReal_nonneg
      rcases (ENNReal.toReal_eq_zero_iff _).1 h3 with h4 | h4
      · exact h4
      · exact absurd h4 (hkT y)
    · replace hgy := not_lt.mp hgy
      have h1 : (c y - c' y) * g y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 (hc'c y)) hgy
      have h2 := hkF y
      simp only [ENNReal.ofReal_of_nonpos h1] at h2
      exact le_antisymm h2 zero_le
  rw [lintegral_congr_ae hk0]
  simp

/-- If the lower integral over `ℝ³` of the positive part of `(c - c') g` is zero for every
measurable `g`, then so is the iterated integral over a period. That is, `∫⁻ σ in Set.Icc 0 1, ∫⁻ y,
ENNReal.ofReal ((c y - c' y) * g σ y) = 0` for every `g` of `(σ, y)` that is measurable up to a null
set on `[0, 1] × ℝ³`. -/
theorem lintegral_iter_envelope_eq_zero {c c' : Space → ℝ}
    (henv : ∀ g : Space → ℝ, Measurable g → ∫⁻ y, ENNReal.ofReal ((c y - c' y) * g y) = 0)
    {g : ℝ → Space → ℝ} (hg : AEMeasurable (fun z : ℝ × Space => g z.1 z.2) Coercive.Internal.PieceAbsorb.slabMeasure) :
    ∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ENNReal.ofReal ((c y - c' y) * g σ y) = 0 := by
  obtain ⟨g', hg'm, hgg'⟩ := hg
  have hae : ∀ᵐ σ ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), ∀ᵐ y ∂(volume : Measure Space),
      g σ y = g' (σ, y) := Measure.ae_ae_of_ae_prod hgg'
  have h1 : ∀ᵐ σ ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
      ∫⁻ y, ENNReal.ofReal ((c y - c' y) * g σ y) = 0 := by
    filter_upwards [hae] with σ hσ
    have hc : (fun y => ENNReal.ofReal ((c y - c' y) * g σ y)) =ᵐ[volume]
        fun y => ENNReal.ofReal ((c y - c' y) * g' (σ, y)) :=
      hσ.mono fun y hy => by simp only [hy]
    rw [lintegral_congr_ae hc]
    exact henv _ (hg'm.comp measurable_prodMk_left)
  rw [lintegral_congr_ae h1]
  simp

/-- For every bilinear map `A` on `ℝ³`, `‖vortGradMap A‖ ≤ 81 ‖A‖`. -/
theorem norm_vortGradMap_le (A : Space →L[ℝ] Space →L[ℝ] Space) : ‖vortGradMap A‖ ≤ 81 * ‖A‖ := by
  unfold vortGradMap
  have hin : ∀ m : Fin 3, ‖∑ j : Fin 3, vortGrad A j m • unitVector j‖ ≤ 27 * ‖A‖ := by
    intro m
    calc ‖∑ j : Fin 3, vortGrad A j m • unitVector j‖ ≤ ∑ j : Fin 3, ‖vortGrad A j m • unitVector j‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _j : Fin 3, 9 * ‖A‖ := Finset.sum_le_sum fun j _ => by
          rw [norm_smul, norm_unitVector, mul_one, Real.norm_eq_abs]
          exact abs_vortGrad_le A j m
      _ = 27 * ‖A‖ := by simp; ring
  calc ‖∑ m : Fin 3, (innerSL ℝ (unitVector m)).smulRight (∑ j : Fin 3, vortGrad A j m • unitVector j)‖
      ≤ ∑ m : Fin 3, ‖(innerSL ℝ (unitVector m)).smulRight (∑ j : Fin 3, vortGrad A j m • unitVector j)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _m : Fin 3, 27 * ‖A‖ := Finset.sum_le_sum fun m _ => by
        rw [ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm, norm_unitVector, one_mul]
        exact hin m
    _ = 81 * ‖A‖ := by simp; ring

/-- For a model `W` with weak second derivative `HW` and constant `D`, that is
`IsWeakSecondDerivState W HW D`, `vortGradSupWith HW y ≤ 81 |D|` for every `y`. -/
theorem vortGradSupWith_le {W : ℝ → Space → Space} {HW : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)}
    {D : ℝ} (hW : IsWeakSecondDerivState W HW D) (y : Space) : vortGradSupWith HW y ≤ 81 * |D| := by
  unfold vortGradSupWith
  refine Real.iSup_le (fun p => ?_) (by positivity)
  refine (norm_vortGradMap_le _).trans ?_
  have h1 := (hW.decay p.1 (axialRot p.2 y)).2.2
  have ht : 1 ≤ (1 + ‖axialRot p.2 y‖) ^ 3 := one_le_pow₀ (by linarith [norm_nonneg (axialRot p.2 y)])
  have h2 : D / (1 + ‖axialRot p.2 y‖) ^ 3 ≤ |D| := by
    calc D / (1 + ‖axialRot p.2 y‖) ^ 3 ≤ |D| / (1 + ‖axialRot p.2 y‖) ^ 3 :=
          div_le_div_of_nonneg_right (le_abs_self D) (by positivity)
      _ ≤ |D| := div_le_self (abs_nonneg D) ht
  linarith

end Internal.PieceDensity

end CoerciveWeak

end Breakdown
