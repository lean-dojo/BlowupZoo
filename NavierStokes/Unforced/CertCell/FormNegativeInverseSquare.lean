/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.TopStatements
public import NavierStokes.Unforced.FracCert.InverseSquare

/-!
# The Hardy inequality for a perturbation

The velocity coefficient of a mode may be negative like `−B/(r² + z²)`, and the Hardy inequality in
three dimensions controls this term. The main result is
`Breakdown.CertCell.perturbation_inverseSquare`: for every perturbation `(v, G, H, g)`, the integral
over one period and `ℝ³` of `‖v‖²/‖y‖²` is at most four times that of `matSq G`.
`NavierStokes.Unforced.CertCell.FormNegativeFinite` uses it for the finiteness of the negative half
plane form, and five modules of `CellReduction` on the adjoint fields use the inequality at one
time, `Breakdown.CertCell.Internal.slice_inverseSquare_lintegral`.

## Motivation

The velocity coefficient of a mode may be negative like `−B/(r² + z²)`. To control this term
one needs `|v|²/|y|²` to be integrable for every perturbation. This module proves the Hardy
inequality that gives it. It serves the finiteness of the negative half plane form in the
cell layer (question `unforced`), and the adjoint bounds of the reduction to a certificate.

## The idea

For a field `w` on `ℝ³` with weak gradient `A` and `∫ |w|⁶ < ∞`,
`∫ |w|²/|y|² ≤ 4 ∫ |A|²`. This is the Hardy inequality in three dimensions; the integrability
of the sixth power excludes a constant. The proof here reduces to the inequality of the
fractional certificate folder when `∫ |A|²` is finite. A perturbation has a weak gradient and
a finite sixth power at almost every time, so the inequality holds at almost every time and
can be integrated over one period.

## Main results

* **general lemma** `Breakdown.CertCell.Internal.slice_inverseSquare_lintegral`: for measurable `w`
  with weak gradient `A` and `∫ ‖w‖⁶ < ∞`, `∫ ‖w‖²/‖y‖² ≤ 4 ∫ matSq (A y)`, as an inequality in
  `[0, ∞]`.
* **all** `Breakdown.CertCell.perturbation_inverseSquare`: for every perturbation `(v, G, H, g)`,
  the integral over one period and `ℝ³` of `‖v‖²/‖y‖²` is at most four times that of `matSq G`.

The module has 2 private lemmas on the nonnegativity and the continuity of `matSq`.

## Relations

The inequality on `ℝ³` is `Breakdown.SteadyCert.inverseSquareBound`
(`NavierStokes.Unforced.FracCert.InverseSquare`).
`Breakdown.CertCell.Internal.FormNegative.velocity_inverse_sum_lt_top`
(`NavierStokes.Unforced.CertCell.FormNegativeFinite`) uses `perturbation_inverseSquare`, and
five modules of `CellReduction` on the adjoint fields use `slice_inverseSquare_lintegral`.

## What stays open

Nothing: the inequality is proved for all fields as stated.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace Breakdown

namespace CertCell

namespace Internal

/-- The Hardy inequality on `ℝ³`: `∫ ‖w‖²/‖y‖² ≤ 4 ∫ matSq (A y)` for a field `w` with weak gradient
`A`. Here `w` and `A` are measurable, `∫ ‖w‖⁶` is finite, and both sides are integrals with values
in `[0, ∞]`. The proof is trivial when the right side is infinite; otherwise `matSq (A y)` is
integrable and `w` is in `L⁶`, and it applies `Breakdown.SteadyCert.inverseSquareBound` and converts
the real integrals. -/
theorem slice_inverseSquare_lintegral (w : Space → Space) (A : Space → (Space →L[ℝ] Space))
    (hw : AEStronglyMeasurable w volume) (hA : AEStronglyMeasurable A volume)
    (hg : IsWeakGradient w A) (h6 : ∫⁻ y, ENNReal.ofReal (‖w y‖ ^ 6) < ⊤) :
    ∫⁻ y, ENNReal.ofReal (‖w y‖ ^ 2 / ‖y‖ ^ 2) ≤ 4 * ∫⁻ y, ENNReal.ofReal (matSq (A y)) := by
  by_cases hfin : ∫⁻ y, ENNReal.ofReal (matSq (A y)) = ⊤
  · rw [hfin, ENNReal.mul_top (by norm_num)]
    exact le_top
  have heq : (fun y => SteadyCert.entrySq (A y)) = fun y => matSq (A y) := rfl
  have hm : AEStronglyMeasurable (fun y => matSq (A y)) volume :=
    continuous_entrySq.comp_aestronglyMeasurable hA
  have hint : Integrable (fun y => SteadyCert.entrySq (A y)) := by
    rw [heq]
    exact ⟨hm, (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun y => matSq_nonneg _)).2
      (lt_top_iff_ne_top.2 hfin)⟩
  have h6i : Integrable (fun y => ‖w y‖ ^ 6) :=
    ⟨hw.norm.pow 6, (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun y => by positivity)).2 h6⟩
  have hL6 : MemLp w 6 volume := by
    refine (integrable_norm_rpow_iff hw (by norm_num) (by norm_num)).1 ?_
    simpa using h6i
  have hwg : SteadyCert.IsWeakGradientOf w A := by
    intro φ hφ j
    rw [hg.2.2 φ hφ j, neg_neg]
  obtain ⟨hi, hle⟩ := SteadyCert.inverseSquareBound w A hw hL6 hint hwg
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun y => by positivity)]
  have hE : ∫⁻ y, ENNReal.ofReal (matSq (A y)) = ENNReal.ofReal (∫ y, SteadyCert.entrySq (A y)) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun y => matSq_nonneg _)]
    rfl
  rw [hE, ← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal hle

end Internal

/-- For every perturbation `(v, G, H, g)`, the integral over one period and `ℝ³` of `‖v‖²/‖y‖²` is
at most four times that of `matSq G`. -/
theorem perturbation_inverseSquare (Γ : Set Symmetry) (P : ℝ) (v : ℝ → Space → Space)
    (G : ℝ → Space → (Space →L[ℝ] Space)) (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space))
    (g : ℝ → Space → Space) (hv : IsPerturbation Γ P v G H g) :
    periodLIntegral (fun σ y => ‖v σ y‖ ^ 2 / ‖y‖ ^ 2) ≤ 4 * periodLIntegral (fun σ y => matSq (G σ y)) := by
  have hvs : ∀ᵐ σ, AEStronglyMeasurable (v σ) volume := hv.measurable_velocity.prodMk_left
  have hGs : ∀ᵐ σ, AEStronglyMeasurable (G σ) volume := hv.measurable_gradient.prodMk_left
  have hpt : ∀ᵐ σ, ∫⁻ y, ENNReal.ofReal (‖v σ y‖ ^ 2 / ‖y‖ ^ 2)
      ≤ 4 * ∫⁻ y, ENNReal.ofReal (matSq (G σ y)) := by
    filter_upwards [hvs, hGs, hv.weak_gradient, hv.sixth_power] with σ h1 h2 h3 h4
    exact Internal.slice_inverseSquare_lintegral (v σ) (G σ) h1 h2 h3 h4
  unfold periodLIntegral
  rw [← lintegral_const_mul' _ _ (by norm_num)]
  exact lintegral_mono_ae (ae_restrict_of_ae hpt)

end CertCell

end Breakdown
