/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Cert.CoerciveSmoothEpsMeasurable
public import NavierStokes.Unforced.Cert.CoerciveSmoothEpsSummable
public import NavierStokes.Unforced.Cert.CoerciveSmoothEpsTail
public import NavierStokes.Unforced.Cert.CoerciveSmoothEpsPointwise
public import NavierStokes.Unforced.Cert.CoerciveSmoothEpsSumSecondPartials
public import NavierStokes.Unforced.Cert.CoerciveSmoothEpsIntegrable
import PDE.Analysis.ENNReal.Basic

/-!
# The estimate of the eps pairing for a smooth perturbation and mode weights

## Motivation

The multiplier field has a part weighted by `epsW`, built from the curl of the modes. Paired
with the linearized equation it should give a positive term proportional to the frequency of
each mode. This module proves the lower bound of that pairing for a smooth perturbation. It
serves the coercive estimate of a certificate (question `unforced`). The chains coercive and
cell reach it.

## The idea

The eps pairing is the sum over the modes `ι` of `T_ι = ∫∫ I_ι(F)`, where
`I_ι(f) = Re(i ε_ι ω_ι · conj(ω_ι(f)))`, `ω_ι` is the curl mode of `v`, `ω_ι(f)` that of `f`,
`ε_ι(y)` is the weight `epsW` of the class of `ι`, and `F = smoothRight P W v`. The curl of `F`
contains the time derivative and the rotation about the axis. On the mode `ι` they act as
the multiplication by `i dop_ι`, with the shifted frequency `dop_ι = 2π ι₁/P + ι₂ · rate`. This
gives `ε_ι dop_ι |ω_ι|² = |ε_ι| |dop_ι| |ω_ι|²` by the sign condition of admissible weights; it
is the density `modeEpsPos`. The other terms give a pointwise inequality
`modeEpsPos + modeEpsRest + epsGradTerm + I_ι(−Δv) ≤ I_ι(F)`, with `modeEpsRest ≤ 0`. The viscous
term satisfies `0 ≤ ∫ (I_ι(−Δv) + epsGradTerm) dy` at each time. Integration gives the bound
for one mode. The sum over the modes needs that the `T_ι` are summable and that the integral
of `Σ_ι (−modeEpsRest)` is finite.

## Main results

* **all** `Breakdown.Coercive.modeEpsEstimateSmoothHolds_of`: the propositions
  `ModeSquareSumHolds`, `SmoothPerturbationIsPerturbationHolds` and
  `WeightedSumSecondPartialsPairingHolds` imply `ModeEpsEstimateSmoothHolds`. That is: for
  admissible mode weights, valid flow bounds, a divergence-free periodic profile `W` of class
  `C²` with decay, and a smooth perturbation `v`, the eps pairing of `v` with
  `smoothRight P W v` satisfies `IsSplitLowerBound` with the positive part `modeEpsPos` and the
  rest `modeEpsRest`.
* **all** `Breakdown.Coercive.SmoothEpsInternal.epsMode_bound`: under the same hypotheses, for
  each mode `ι`, `∫∫ modeEpsPos + (−T_ι)⁺ ≤ (T_ι)⁺ + ∫∫ (−modeEpsRest)` over one period, where `x⁺`
  is the positive part.
* **general lemma** `Breakdown.Coercive.SmoothEpsInternal.lintegral_slab_eq`,
  `Breakdown.Coercive.SmoothEpsInternal.integral_slab_eq`: the iterated integral over one
  period equals the integral for the product measure on `[0, 1] × ℝ³`, for a measurable
  nonnegative function and for an integrable function.

## Relations

The pointwise inequality is `Breakdown.Coercive.SmoothEpsInternal.epsIntegrand_lower`, the
bound of the viscous term is `Breakdown.Coercive.SmoothEpsInternal.epsSumSecondPartials_lower`,
the summability is `Breakdown.Coercive.SmoothEpsInternal.summable_epsModeTerm`, the finiteness
is `Breakdown.Coercive.SmoothEpsInternal.lintegral_negRest_lt_top`, and the passage to the sum
is `Breakdown.Coercive.SmoothEpsInternal.isSplitLowerBound_of_modes`. The proposition
`Breakdown.Coercive.ModeEpsEstimateSmoothHolds` is defined in
`NavierStokes.Unforced.Cert.CoerciveNodes`. The result is a node of
`Breakdown.Coercive.multiplierDensityHolds_proof`.

The module uses the shared lemmas `PDE.Analysis.ofReal_add_neg_le_of_le_add` of
`PDE.Analysis.ENNReal.Basic`.

## What stays open

The three propositions are hypotheses here; other modules prove them. The estimate is a
lower bound by a positive density and a nonpositive rest. That the positive density wins is
not proved here; it is the content of the conditions on the weights.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory

noncomputable section

namespace Breakdown

namespace Coercive

namespace SmoothEpsInternal

theorem lintegral_slab_eq {F : ℝ → Space → ℝ≥0∞} (hF : AEMeasurable (fun z : ℝ × Space => F z.1 z.2) slabMeasure) :
    (∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, F σ y) = ∫⁻ z, F z.1 z.2 ∂slabMeasure :=
  (lintegral_prod (fun z : ℝ × Space => F z.1 z.2) hF).symm

theorem integral_slab_eq {F : ℝ → Space → ℝ} (hF : Integrable (fun z : ℝ × Space => F z.1 z.2) slabMeasure) :
    (∫ σ in Set.Icc (0 : ℝ) 1, ∫ y, F σ y) = ∫ z, F z.1 z.2 ∂slabMeasure :=
  (integral_prod (fun z : ℝ × Space => F z.1 z.2) hF).symm

theorem epsMode_bound (hPars : ModeSquareSumHolds) (hSP : SmoothPerturbationIsPerturbationHolds)
    (hSsp : WeightedSumSecondPartialsPairingHolds)
    {C : Type} {m : ModeWeights C} {P : ℝ} {b : FlowBounds C} {w : Space → ℝ}
    {W : ℝ → Space → Space} {w₀ epsSup epsGradSup ratio : ℝ} {v : ℝ → Space → Space}
    (hS : EpsSetting m P b w W w₀ epsSup epsGradSup ratio v) (ι : ℤ × ℤ) :
    (∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ENNReal.ofReal (modeEpsPos m P (gradField v) ι σ y))
        + ENNReal.ofReal (-epsModeTerm m v (smoothRight P W v) ι)
      ≤ ENNReal.ofReal (epsModeTerm m v (smoothRight P W v) ι)
        + ∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y,
          ENNReal.ofReal (-modeEpsRest m W v (gradField v) (secondDerivField v) ι σ y) := by
  have hPm : AEMeasurable (fun z : ℝ × Space => modeEpsPos m P (gradField v) ι z.1 z.2) slabMeasure :=
    aemeasurable_modeEpsPos hS ι
  have hRm : AEMeasurable (fun z : ℝ × Space => modeEpsRest m W v (gradField v) (secondDerivField v) ι z.1 z.2)
      slabMeasure := aemeasurable_modeEpsRest hS ι
  obtain ⟨hI, hL, hE⟩ := integrable_epsTerms hPars hSP hS ι
  have hT : epsModeTerm m v (smoothRight P W v) ι =
      ∫ z, epsIntegrand m v (smoothRight P W v) ι z.1 z.2 ∂slabMeasure :=
    integral_slab_eq (F := fun σ y => epsIntegrand m v (smoothRight P W v) ι σ y) hI
  have hLE0 := integral_slab_eq (F := fun σ y => epsIntegrand m v (negSumSecondPartials v) ι σ y + epsGradTerm m v ι σ y)
    (hL.add hE)
  rw [lintegral_slab_eq (F := fun σ y => ENNReal.ofReal (modeEpsPos m P (gradField v) ι σ y))
      hPm.ennreal_ofReal,
    lintegral_slab_eq (F := fun σ y => ENNReal.ofReal (-modeEpsRest m W v (gradField v) (secondDerivField v) ι σ y))
      hRm.neg.ennreal_ofReal, hT]
  have hPer : ∀ᵐ σ ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
      0 ≤ ∫ y, (epsIntegrand m v (negSumSecondPartials v) ι σ y + epsGradTerm m v ι σ y) := by
    filter_upwards [hL.prod_right_ae, hE.prod_right_ae] with σ h1 h2
    rw [integral_add h1 h2]
    have := epsSumSecondPartials_lower hSsp hS ι σ
    linarith
  have hLE : 0 ≤ ∫ z, (epsIntegrand m v (negSumSecondPartials v) ι z.1 z.2 + epsGradTerm m v ι z.1 z.2) ∂slabMeasure := by
    rw [← hLE0]
    exact integral_nonneg_of_ae hPer
  set Ps : ℝ × Space → ℝ := fun z => modeEpsPos m P (gradField v) ι z.1 z.2 with hPs
  set Rs : ℝ × Space → ℝ := fun z => modeEpsRest m W v (gradField v) (secondDerivField v) ι z.1 z.2 with hRs
  set Is : ℝ × Space → ℝ := fun z => epsIntegrand m v (smoothRight P W v) ι z.1 z.2 with hIs
  set Ls : ℝ × Space → ℝ := fun z => epsIntegrand m v (negSumSecondPartials v) ι z.1 z.2 with hLs
  set Es : ℝ × Space → ℝ := fun z => epsGradTerm m v ι z.1 z.2 with hEs
  by_cases hB : (∫⁻ z, ENNReal.ofReal (-Rs z) ∂slabMeasure) = ⊤
  · rw [hB]
    simp
  have hRi : Integrable (fun z => -Rs z) slabMeasure :=
    (lintegral_ofReal_ne_top_iff_integrable hRm.neg.aestronglyMeasurable
      (ae_of_all _ fun z => neg_nonneg.mpr (modeEpsRest_nonpos m W v _ _ ι z.1 z.2))).1 hB
  have h1 : Integrable (fun z => Is z + -Rs z) slabMeasure := hI.add hRi
  have h2 : Integrable (fun z => Is z + -Rs z - Es z) slabMeasure := h1.sub hE
  have hg : Integrable (fun z => Is z + -Rs z - Es z - Ls z) slabMeasure := h2.sub hL
  have hPle : ∀ z, Ps z ≤ Is z + -Rs z - Es z - Ls z := fun z => by
    have := epsIntegrand_lower hS ι z.1 z.2
    simp only [hPs, hRs, hIs, hEs, hLs]
    linarith
  have hPi : Integrable Ps slabMeasure :=
    hg.mono' hPm.aestronglyMeasurable (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (modeEpsPos_nonneg m P _ ι z.1 z.2)]
      exact hPle z)
  have hmono : ∫ z, Ps z ∂slabMeasure ≤ ∫ z, (Is z + -Rs z - Es z - Ls z) ∂slabMeasure :=
    integral_mono hPi hg hPle
  have e1 := integral_sub h2 hL
  have e2 := integral_sub h1 hE
  have e3 := integral_add hI hRi
  have e4 := integral_add hL hE
  rw [← ofReal_integral_eq_lintegral_ofReal hPi (ae_of_all _ fun z => modeEpsPos_nonneg m P _ ι z.1 z.2),
    ← ofReal_integral_eq_lintegral_ofReal hRi
      (ae_of_all _ fun z => neg_nonneg.mpr (modeEpsRest_nonpos m W v _ _ ι z.1 z.2))]
  exact ofReal_add_neg_le_of_le_add (integral_nonneg fun z => modeEpsPos_nonneg m P _ ι z.1 z.2)
    (integral_nonneg fun z => neg_nonneg.mpr (modeEpsRest_nonpos m W v _ _ ι z.1 z.2)) (by linarith)

end SmoothEpsInternal

open SmoothEpsInternal in
theorem modeEpsEstimateSmoothHolds_of (hPars : ModeSquareSumHolds) (hSP : SmoothPerturbationIsPerturbationHolds)
    (hSsp : WeightedSumSecondPartialsPairingHolds) :
    ModeEpsEstimateSmoothHolds := by
  intro C m P b w W w₀ epsSup epsGradSup ratio hm hb hW hWp hWdiv hWdecay hwb v hv
  have hS : EpsSetting m P b w W w₀ epsSup epsGradSup ratio v := ⟨hm, hb, hW, hWp, hWdiv, hWdecay, hwb, hv⟩
  rw [epsPairing_eq_tsum]
  exact isSplitLowerBound_of_modes (fun σ y ι => modeEpsRest_nonpos m W v _ _ ι σ y)
    (aemeasurable_modeEpsPos hS) (aemeasurable_modeEpsRest hS) (summable_epsModeTerm hPars hSP hS)
    (lintegral_negRest_lt_top hPars hSP hS) (epsMode_bound hPars hSP hSsp hS)

end Coercive

end Breakdown
