/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Cert.CoercivePieceDensityPassageLimit
public import NavierStokes.Unforced.Cert.CoerciveSmoothDensityMeasure
public import NavierStokes.Unforced.Cert.CoerciveSmoothDensityIntegrable

/-!
# Measurability of the positive side of the split density for a smooth perturbation

## Motivation

Fatou's lemma in the limit passage from smooth perturbations to all perturbations needs the
positive side of the split lower bound to be measurable: in space for almost every time, and
in time after integration in space. This module proves it for a smooth perturbation and mode
weights, for the coercive chain and the cell chain (question `unforced`).

## The idea

The positive side is `Σ_ι modePos⁺ + Σ_ι modeRest⁺ + (stretchForm)⁺`. Each term is built from
the amplitudes of the modes of `v`, of its gradient and of its second derivative, from the
weights and from the profile, and it is almost everywhere measurable on the product of a
period and space. A countable sum of such functions is again almost everywhere measurable.
The two statements follow by restriction to almost every time and by integration in space.

## Main results

* **all** `Breakdown.Coercive.Internal.DensityPassage.splitLeft_aemeasurable`: for admissible
  mode weights, a profile `W` that is twice continuously differentiable and decays, and a
  smooth perturbation `v`: for almost every time in `[0, 1]` the positive side `splitLeft` with
  the terms `modePos`, `modeRest` and the stretch form of `v` is almost everywhere measurable
  in `y`, and its integral in `y` is almost everywhere measurable in the time.

The module has this one declaration.

## Relations

The module uses the measurability of the single terms from
`NavierStokes.Unforced.Cert.CoerciveSmoothDensityMeasure` and the integrability of the stretch
form from `NavierStokes.Unforced.Cert.CoerciveSmoothDensityIntegrable`.
`NavierStokes.Unforced.Cert.CoerciveDensityPassage` uses the result for the two measurability
hypotheses of `Breakdown.Coercive.Internal.PassageLimit.isSplitLowerBound_of_liminf`.

## What stays open

Nothing: the statement is proved for every smooth perturbation and all admissible weights.
-/

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory

noncomputable section

namespace Breakdown

namespace Coercive

namespace Internal.DensityPassage

open PairingSplitInternal (periodMeasure)

theorem splitLeft_aemeasurable {C : Type} {m : ModeWeights C} {P : ℝ} {b : FlowBounds C}
    {w : Space → ℝ} {W v : ℝ → Space → Space} {w₀ epsSup epsGradSup ratio : ℝ}
    (hm : m.IsAdmissible P b w w₀ epsSup epsGradSup ratio)
    (hW : ContDiff ℝ 2 (fun z : ℝ × Space => W z.1 z.2))
    (hWdecay : ∃ D, ∀ σ y, ∀ j ≤ 2, ‖iteratedFDeriv ℝ j (W σ) y‖ ≤ D / (1 + ‖y‖) ^ (j + 1))
    (hv : IsSmoothPerturbation P v) :
    (∀ᵐ σ ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
        AEMeasurable (fun y => splitLeft (fun σ y ι => modePos m P v (gradField v) ι σ y)
          (fun σ y ι => modeRest m w W v (gradField v) (secondDerivField v) ι σ y) (fun _ _ => 0)
          (stretchForm W v (gradField v)) σ y) volume) ∧
      AEMeasurable (fun σ => ∫⁻ y, splitLeft (fun σ y ι => modePos m P v (gradField v) ι σ y)
          (fun σ y ι => modeRest m w W v (gradField v) (secondDerivField v) ι σ y) (fun _ _ => 0)
          (stretchForm W v (gradField v)) σ y) (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  have hJ : AEMeasurable (fun z : ℝ × Space => stretchForm W v (gradField v) z.1 z.2) periodMeasure :=
    (Internal.SmoothDensity.stretch_integrable hv hW hWdecay).aestronglyMeasurable.aemeasurable
  have hf : AEMeasurable (fun z : ℝ × Space => splitLeft (fun σ y ι => modePos m P v (gradField v) ι σ y)
      (fun σ y ι => modeRest m w W v (gradField v) (secondDerivField v) ι σ y) (fun _ _ => 0)
      (stretchForm W v (gradField v)) z.1 z.2) periodMeasure := by
    unfold splitLeft
    refine (((AEMeasurable.tsum fun ι => ?_).add (AEMeasurable.tsum fun ι => ?_)).add
      aemeasurable_const).add hJ.ennreal_ofReal
    · exact ((Internal.SmoothDensity.aesm_epsPos hm hv ι).aemeasurable.add
        (Internal.SmoothDensity.aesm_muPos hm hv ι).aemeasurable).ennreal_ofReal
    · exact (((Internal.SmoothDensity.aesm_base hm hv ι).aemeasurable.add
        (Internal.SmoothDensity.aesm_epsRest hm hW hv ι).aemeasurable).add
        (Internal.SmoothDensity.aesm_muRest hm hW hv ι).aemeasurable).ennreal_ofReal
  refine ⟨?_, hf.lintegral_prod_right'⟩
  filter_upwards [Measure.ae_ae_of_ae_prod hf.ae_eq_mk] with σ hσ
  exact ⟨fun y => hf.mk _ (σ, y), hf.measurable_mk.comp measurable_prodMk_left, hσ⟩

end Internal.DensityPassage

end Coercive

end Breakdown
