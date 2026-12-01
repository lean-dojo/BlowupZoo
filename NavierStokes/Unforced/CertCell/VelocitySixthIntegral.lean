/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.CertCell.BridgeStatements
public import NavierStokes.Unforced.CertCell.SixthPowerStatements
public import NavierStokes.Unforced.Cert.StatementLemmas
public import PDE.Analysis.ENNReal.Basic

/-!
# The `L⁶` norm of the velocity of a perturbation is integrable over a period

By the Sobolev inequality `(∫ |w|⁶)^(1/3) ≤ C ∫ |G|²`, the `L⁶` norm in space of the velocity of a
perturbation is integrable over a period, because its gradient is square integrable there.
`Breakdown.CertCell.Bridge.velocitySixthIntegral` states it: if `SixthPowerGradientBound C` holds
for some `C`, then `∫ (∫ |v σ|⁶ dy)^(1/6) dσ` over `[0, 1]` is finite for every perturbation. The
hypothesis is proved in `NavierStokes.Unforced.CertCell.SixthPower`, and seven modules use the
theorem, among them `NavierStokes.Unforced.CertCell.AssemblyTailGain`.

## Motivation

Several estimates of the cell layer integrate the `L⁶` norm in space of the velocity of a
perturbation over one period in time. Is this integral finite? The class of perturbations
gives the `L⁶` norm at almost every time and the `L²` norm of the gradient in space-time. This
module derives the finiteness from the Sobolev inequality. It serves the cell layer, which
derives the coercive clause of an extended certificate from a cell system (question
`unforced`).

## The idea

Let `C` be a constant of the Sobolev inequality `(∫ |w|⁶)^{1/3} ≤ C ∫ |G|²` for fields with a
weak gradient. For almost every time `σ` the slice `v σ` has the weak gradient `G σ`, a finite
sixth power integral and a finite gradient integral. Since `a^{1/6} ≤ 1 + a^{1/3}` for
`a ≥ 0`, `(∫ |v σ|⁶)^{1/6} ≤ 1 + max(C, 0) ∫ |G σ|²`. Integrate over `σ` in `[0, 1]`: the right
side is finite because the gradient of a perturbation is square integrable on a period.

## Main results

* **all** `Breakdown.CertCell.Bridge.velocitySixthIntegral`: if `SixthPowerGradientBound C`
  holds for some `C`, then `VelocitySixthIntegralHolds` holds: for every perturbation
  (`IsPerturbation Γ P v G H g`), `∫ (∫ |v σ|⁶ dy)^{1/6} dσ` over `[0, 1]` is finite.

The module has 5 private lemmas.

## Relations

The proposition is defined in `NavierStokes.Unforced.CertCell.BridgeStatements`, and
`Breakdown.SixthPowerGradientBound` in `NavierStokes.Unforced.CertCell.SixthPowerStatements`.
The hypothesis is proved in `NavierStokes.Unforced.CertCell.SixthPower`
(`Breakdown.sixthPowerGradientBound_four_thirds`). The theorem is used in seven modules, among
them `NavierStokes.Unforced.CertCell.AssemblyBandIntegrable` and
`NavierStokes.Unforced.CertCell.AssemblyRowExpansionLow`.

## What stays open

Nothing: the statement is proved for every perturbation, from a Sobolev constant that the
library proves.
-/

open PDE.Analysis

@[expose] public section

open scoped ENNReal
open MeasureTheory

noncomputable section

namespace Breakdown

namespace CertCell

namespace Bridge

private lemma ofReal_integral_eq_lintegral_of_lt_top {f : Space → ℝ} (hf : AEStronglyMeasurable f volume)
    (h0 : ∀ y, 0 ≤ f y) (hfin : ∫⁻ y, ENNReal.ofReal (f y) < ⊤) :
    ENNReal.ofReal (∫ y, f y) = ∫⁻ y, ENNReal.ofReal (f y) := by
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall h0) hf]
  exact ENNReal.ofReal_toReal hfin.ne

private lemma sixth_root_le_of_gradient {C : ℝ} (hC : SixthPowerGradientBound C) (w : Space → Space)
    (G : Space → (Space →L[ℝ] Space)) (hW : IsWeakGradient w G)
    (hwm : AEStronglyMeasurable w volume) (hGm : AEStronglyMeasurable G volume)
    (h6 : ∫⁻ y, ENNReal.ofReal (‖w y‖ ^ 6) < ⊤) (h2 : ∫⁻ y, ENNReal.ofReal (matSq (G y)) < ⊤) :
    (∫⁻ y, ENNReal.ofReal (‖w y‖ ^ 6)) ^ ((1 : ℝ) / 6)
      ≤ 1 + ENNReal.ofReal (max C 0) * ∫⁻ y, ENNReal.ofReal (matSq (G y)) := by
  refine (rpow_sixth_le_one_add_rpow_third _).trans (add_le_add le_rfl ?_)
  have hA := ofReal_integral_eq_lintegral_of_lt_top (f := fun y => ‖w y‖ ^ 6)
    ((continuous_norm.pow 6).comp_aestronglyMeasurable hwm) (fun y => by positivity) h6
  have hB := ofReal_integral_eq_lintegral_of_lt_top (f := fun y => matSq (G y))
    (continuous_entrySq.comp_aestronglyMeasurable hGm) (fun y => matSq_nonneg (G y)) h2
  rw [← hA, ← hB, ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun y => by positivity) (by norm_num),
    ← ENNReal.ofReal_mul (le_max_right C 0)]
  apply ENNReal.ofReal_le_ofReal
  refine (hC w G hW h6 h2).trans ?_
  exact mul_le_mul_of_nonneg_right (le_max_left C 0) (integral_nonneg fun y => matSq_nonneg (G y))

/-- If `SixthPowerGradientBound C` holds for some `C`, then `VelocitySixthIntegralHolds` holds. It
says that for every perturbation (`IsPerturbation Γ P v G H g`), `∫ (∫ |v σ|⁶ dy)^{1/6} dσ` over
`[0, 1]` is finite. -/
theorem velocitySixthIntegral (hS : ∃ C : ℝ, SixthPowerGradientBound C) : VelocitySixthIntegralHolds := by
  obtain ⟨C, hC⟩ := hS
  intro Γ P v G H g hp
  have hvm := hp.measurable_velocity
  have hGm := hp.measurable_gradient
  rw [Measure.volume_eq_prod] at hvm hGm
  have hBm : AEMeasurable (fun σ => ∫⁻ y, ENNReal.ofReal (matSq (G σ y)))
      (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
    refine AEMeasurable.restrict ?_
    exact AEMeasurable.lintegral_prod_right' (f := fun z : ℝ × Space => ENNReal.ofReal (matSq (G z.1 z.2)))
      (ENNReal.measurable_ofReal.comp_aemeasurable
        (continuous_entrySq.comp_aestronglyMeasurable hGm).aemeasurable)
  have hfin : ∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ENNReal.ofReal (matSq (G σ y)) < ⊤ := hp.gradient_finite
  have hae : ∀ᵐ σ ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
      (∫⁻ y, ENNReal.ofReal (‖v σ y‖ ^ 6)) ^ ((1 : ℝ) / 6)
        ≤ 1 + ENNReal.ofReal (max C 0) * ∫⁻ y, ENNReal.ofReal (matSq (G σ y)) := by
    have h1 := ae_lt_top' hBm hfin.ne
    have h2 := ae_restrict_of_ae (s := Set.Icc (0 : ℝ) 1)
      (hp.weak_gradient.and (hp.sixth_power.and (hvm.prodMk_left.and hGm.prodMk_left)))
    filter_upwards [h1, h2] with σ hB hσ
    exact sixth_root_le_of_gradient hC (v σ) (G σ) hσ.1 hσ.2.2.1 hσ.2.2.2 hσ.2.1 hB
  refine (lintegral_mono_ae hae).trans_lt ?_
  rw [lintegral_add_left measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine ENNReal.add_lt_top.2 ⟨?_, ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin⟩
  simp

end Bridge

end CertCell

end Breakdown
