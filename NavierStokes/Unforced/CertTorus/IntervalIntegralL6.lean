/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertTorus.KernelStatementsIntegral

/-!
# An integral in time with values in `L⁶` is the integral in time at almost every point

An integral in time of elements of `L⁶` is, at almost every point `y`, the integral in time of the
values at `y`. `Breakdown.FarField.intervalIntegralL6_holds` proves `IntervalIntegralL6`: if
`f : ℝ → L⁶` is integrable from `a` to `b` and `G` is measurable in `(σ, y)` with `f σ = G σ` almost
everywhere for each `σ` in `(a, b)`, then `∫ f` equals `y ↦ ∫ G σ y dσ` almost everywhere.
`NavierStokes.Unforced.CertTorus.IntegralEquationClosed` uses it, as a hypothesis of
`Breakdown.FarField.duhamelVelocityAE_holds`.

## Motivation

The Duhamel formula of an orbit, read on velocities, contains an integral in time of
elements of `L⁶`. The integral equation of a profile contains, at each point `y`, an integral
in time of numbers. This module identifies the two: the proposition `IntervalIntegralL6`. It
serves the integral equation of an orbit in the proof that a weak profile gives a profile, on
the way from a cell system to the statement on the torus (question `unforced`).

## The idea

Two locally integrable functions are equal almost everywhere if they have the same integral
over every measurable set `K` of finite measure. The integral over `K` is a continuous linear
map on `L⁶`, of norm at most `|K|^{5/6}` by the inequality of Hölder. A continuous linear map
commutes with the integral in time. So the integral over `K` of the `L⁶` valued integral is
the integral in time of the integrals over `K`, and the theorem of Fubini exchanges the two
integrations of the jointly measurable representative `G`.

## Main results

* **general lemma** `Breakdown.FarField.intervalIntegralL6_holds`: the proposition
  `IntervalIntegralL6`. Let `a ≤ b`, let `f : ℝ → L⁶` be integrable on the interval, and let
  `G` be measurable in `(σ, y)` with `f σ = G σ` almost everywhere for each `σ` in `(a, b)`.
  Then `∫ f` equals `y ↦ ∫ G σ y dσ` almost everywhere, both integrals from `a` to `b`.
* **definition** `Breakdown.FarField.Internal.IntervalIntegralL6.setIntegralL6`: for a set `K`
  of finite measure, the continuous linear map `h ↦ ∫ h` over `K` on `L⁶`.
* **general lemma** `Breakdown.FarField.Internal.IntervalIntegralL6.setIntegralL6_apply`: its value.

The module has 2 private lemmas, the bound of Hölder and integrability on `K`.

## Relations

`Breakdown.FarField.IntervalIntegralL6` is defined in
`NavierStokes.Unforced.CertTorus.KernelStatementsIntegral`. The theorem is used in
`NavierStokes.Unforced.CertTorus.IntegralEquationClosed`; it is a hypothesis of
`Breakdown.FarField.duhamelVelocityAE_holds`.

## What stays open

Nothing: the statement is a general lemma on integrals with values in `L⁶(ℝ³)`, proved as
stated.
-/

@[expose] public section

open MeasureTheory Set Real Filter
open scoped ENNReal

noncomputable section

namespace Breakdown.FarField

open Freq

namespace Internal.IntervalIntegralL6

private lemma lintegral_enorm_le (h : L6R) (K : Set Space) :
    ∫⁻ y in K, ‖(h : Space → Space) y‖ₑ ≤ ‖h‖ₑ * volume K ^ (5 / 6 : ℝ) := by
  rw [← eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable h).restrict]
  have hexp : (1 / (1 : ℝ≥0∞).toReal - 1 / (6 : ℝ≥0∞).toReal) = (5 / 6 : ℝ) := by
    rw [ENNReal.toReal_one, ENNReal.toReal_ofNat]; norm_num
  calc eLpNorm (h : Space → Space) 1 (volume.restrict K)
      ≤ eLpNorm (h : Space → Space) 6 (volume.restrict K) *
          (volume.restrict K) univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (6 : ℝ≥0∞).toReal) :=
        eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num) (Lp.aestronglyMeasurable h).restrict
    _ ≤ ‖h‖ₑ * volume K ^ (5 / 6 : ℝ) := by
        rw [Measure.restrict_apply_univ, Lp.eNorm_def, hexp]
        gcongr
        exact Measure.restrict_le_self

private lemma integrableOn_of_mem (h : L6R) {K : Set Space} (hK : volume K < ∞) :
    IntegrableOn (h : Space → Space) K := by
  refine ⟨(Lp.aestronglyMeasurable h).restrict, ?_⟩
  unfold HasFiniteIntegral
  exact (lintegral_enorm_le h K).trans_lt
    (ENNReal.mul_lt_top eNorm_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hK.ne))

/-- For a set `K` of finite measure, the continuous linear map `h ↦ ∫ h` over `K` on `L⁶`. -/
def setIntegralL6 (K : Set Space) (hK : volume K < ∞) : L6R →L[ℝ] Space :=
  LinearMap.mkContinuous
    { toFun := fun h => ∫ y in K, (h : Space → Space) y
      map_add' := fun h₁ h₂ => by
        rw [← integral_add (integrableOn_of_mem h₁ hK) (integrableOn_of_mem h₂ hK)]
        exact integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_add h₁ h₂))
      map_smul' := fun c h => by
        rw [RingHom.id_apply, ← integral_smul]
        exact integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_smul c h)) }
    ((volume K ^ (5 / 6 : ℝ)).toReal) (fun h => by
      have h1 := (eNorm_integral_le_lintegral_eNorm (μ := volume.restrict K)
        (fun y => (h : Space → Space) y)).trans (lintegral_enorm_le h K)
      show ‖∫ y in K, (h : Space → Space) y‖ ≤ _
      rw [← toReal_eNorm (∫ y in K, (h : Space → Space) y), ← toReal_eNorm h, mul_comm,
        ← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono
        (ENNReal.mul_ne_top eNorm_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hK.ne)) h1)

/-- The value of `setIntegralL6 K hK` at `h` in `L⁶` is the integral of `h` over `K`. -/
lemma setIntegralL6_apply (K : Set Space) (hK : volume K < ∞) (h : L6R) :
    setIntegralL6 K hK h = ∫ y in K, (h : Space → Space) y := rfl

end Internal.IntervalIntegralL6

open Internal.IntervalIntegralL6 in
/-- The proposition `IntervalIntegralL6`. Let `a ≤ b`, let `f : ℝ → L⁶` be integrable on the
interval, and let `G` be measurable in `(σ, y)` with `f σ = G σ` almost everywhere for each `σ` in
`(a, b)`. Then `∫ f` equals `y ↦ ∫ G σ y dσ` almost everywhere, both integrals from `a` to `b`. -/
theorem intervalIntegralL6_holds : IntervalIntegralL6 := by
  intro f a b hab hf G hG hfG
  simp_rw [intervalIntegral.integral_of_le hab]
  have hfi : Integrable f (volume.restrict (Ioc a b)) := hf.1
  have hIoo : ∀ᵐ σ ∂(volume.restrict (Ioc a b)), σ ∈ Ioo a b := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact ae_restrict_mem measurableSet_Ioo
  have hprod : ∀ K : Set Space, volume K < ∞ →
      Integrable (fun p : ℝ × Space => G p.1 p.2) ((volume.restrict (Ioc a b)).prod (volume.restrict K)) := by
    intro K hK
    refine ⟨hG.aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    rw [lintegral_prod _ (hG.eNorm.aemeasurable)]
    calc ∫⁻ σ, (∫⁻ y in K, ‖G σ y‖ₑ) ∂(volume.restrict (Ioc a b))
        ≤ ∫⁻ σ, ‖f σ‖ₑ * volume K ^ (5 / 6 : ℝ) ∂(volume.restrict (Ioc a b)) := by
          refine lintegral_mono_ae ?_
          filter_upwards [hIoo] with σ hσ
          calc ∫⁻ y in K, ‖G σ y‖ₑ
              = ∫⁻ y in K, ‖(f σ : Space → Space) y‖ₑ :=
                lintegral_congr_ae (ae_restrict_of_ae ((hfG σ hσ).mono fun y hy => by
                  dsimp only; rw [hy]))
            _ ≤ ‖f σ‖ₑ * volume K ^ (5 / 6 : ℝ) := lintegral_enorm_le (f σ) K
      _ = (∫⁻ σ, ‖f σ‖ₑ ∂(volume.restrict (Ioc a b))) * volume K ^ (5 / 6 : ℝ) :=
          lintegral_mul_const' _ _ (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hK.ne)
      _ < ∞ := ENNReal.mul_lt_top hfi.2 (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hK.ne)
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (fun K _ hK => integrableOn_of_mem _ hK) (fun K _ hK => (hprod K hK).integral_prod_right) ?_
  intro K _ hK
  rw [← setIntegralL6_apply K hK, ← (setIntegralL6 K hK).integral_comp_comm hfi]
  have e2 : ∫ σ, setIntegralL6 K hK (f σ) ∂(volume.restrict (Ioc a b)) =
      ∫ σ, (∫ y in K, G σ y) ∂(volume.restrict (Ioc a b)) := by
    refine integral_congr_ae ?_
    filter_upwards [hIoo] with σ hσ
    exact integral_congr_ae (ae_restrict_of_ae (hfG σ hσ))
  rw [e2]
  exact integral_integral_swap (hprod K hK)

end Breakdown.FarField
