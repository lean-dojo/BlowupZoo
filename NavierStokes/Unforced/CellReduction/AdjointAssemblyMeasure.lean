/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.CellReduction.AdjointAssemblyAlgebra
public import PDE.Analysis.Scalar.Powers

/-!
# Integration over one period: the measure, iterated integrals and integrable pairings

Integrals over one period `[0, 1]` in time and over `ℝ³` are taken here for one product measure, and
the pairings of the adjoint defect are shown integrable for it.
`Breakdown.AdjointDefect.Internal.pairing_integrable`: given `WeightedPairingIntegrableHolds`,
`⟨v, T⟩` is integrable for a perturbation `v` and a measurable `T` with `‖T‖ ≤ C/(1 + ‖y‖)^γ`,
`γ > 5/2`. `NavierStokes.Unforced.CellReduction.AdjointAssembly`,
`NavierStokes.Unforced.CellReduction.AdjointPinCharge` and
`NavierStokes.Unforced.CellReduction.AdjointPotentialBound` use the measure and these lemmas.

## Motivation

The quantities of the clause `adjoint_defect` are iterated integrals over one period `[0, 1]`
in time and over `ℝ³`. To split and to bound them, the assembly needs them as integrals for one
product measure, and it needs each pairing to be integrable. This module supplies both. It
serves the cell chain, in the step from a cell system to an extended certificate
(question `unforced`).

## The idea

`periodMeasure` is the product of the Lebesgue measure on `[0, 1]` and on `ℝ³`. For an
integrable function the iterated integral `∫₀¹ ∫ f` is the integral for this measure, and
`periodLIntegral` is the integral of `max f 0` for it. A field `T` with
`|T| ≤ C/(1 + |y|)^γ` and `γ > 5/2` has `∫₀¹ ∫ |y|² |T|² < ∞`, so its pairing with a
perturbation `v` is integrable by the weighted pairing statement, which rests on Hardy's
inequality. A matrix field `M` with `|M| ≤ B/(1 + |y|)^β` and `β > 3/2` is square integrable,
so `⟨∇v, M⟩` is integrable by the Cauchy–Schwarz inequality.

## Main results

* **definition** `Breakdown.AdjointDefect.Internal.periodMeasure`: the product measure on
  `[0, 1] × ℝ³`.
* **general lemma** `Breakdown.AdjointDefect.Internal.iterated_eq`,
  `Breakdown.AdjointDefect.Internal.periodL_eq`, `Breakdown.AdjointDefect.Internal.aesm_period`:
  iterated integrals over a period are integrals for `periodMeasure`, and measurability passes
  to this measure.
* **all** `Breakdown.AdjointDefect.Internal.pairing_integrable`: given
  `WeightedPairingIntegrableHolds`, a perturbation `v` and a measurable `T` with
  `‖T‖ ≤ C/(1 + ‖y‖)^γ`, `γ > 5/2`, the function `⟨v, T⟩` is integrable over a period.
* **all** `Breakdown.AdjointDefect.Internal.matrix_integrable`,
  `Breakdown.AdjointDefect.Internal.gradient_integrable`: for a perturbation with gradient `G`,
  `|G|²` is integrable over a period, and so is `⟨G, M⟩` for measurable `M` with
  `‖M‖ ≤ B/(1 + ‖y‖)^β`, `β > 3/2`.
* **general lemma** `Breakdown.continuous_entrySq` (in
  `NavierStokes.Unforced.Cert.StatementLemmas`), `Breakdown.matSq_nonneg` (in
  `NavierStokes.Unforced.Cert.StatementLemmas`), `Breakdown.matNorm_le` (in
  `NavierStokes.Unforced.Cert.StatementLemmas`),
  `Breakdown.AdjointDefect.Internal.abs_matrixPairing_le`: the sum of squares of the columns of a
  matrix (`matSq`) is continuous, nonnegative, at most `3 ‖A‖²`, and `|⟨A, B⟩| ≤ matSq A/2 + matSq
  B/2`.

and 5 further lemmas.

* **general lemma** `Breakdown.AdjointDefect.Internal.period_integrable`,
  `Breakdown.ae_slice_finite`, in the last section of the file: basic facts that several modules
  use. Each has its own docstring.

## Relations

The module imports `NavierStokes.Unforced.CellReduction.AdjointAssemblyAlgebra`.
`Breakdown.AdjointDefect.WeightedPairingIntegrableHolds` is proved in
`NavierStokes.Unforced.CellReduction.AdjointAssemblyPairing`.
`NavierStokes.Unforced.CellReduction.AdjointAssembly`,
`NavierStokes.Unforced.CellReduction.AdjointPinCharge` and
`NavierStokes.Unforced.CellReduction.AdjointPotentialBound` use the measure and the
integrability lemmas.

The module uses the shared lemma `Breakdown.space_weight_integrable` of
`NavierStokes.Unforced.Space.Measure`.

## What stays open

Nothing: the lemmas are proved in full generality as stated.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory

noncomputable section

namespace Breakdown

namespace AdjointDefect

namespace Internal

/-- The product of Lebesgue measure on `[0, 1]` and Lebesgue measure on `ℝ³`, as a measure on
`ℝ × ℝ³`: the measure of one period. -/
abbrev periodMeasure : Measure (ℝ × Space) := (volume.restrict (Set.Icc (0 : ℝ) 1)).prod volume

theorem periodMeasure_ac : periodMeasure ≪ (volume : Measure (ℝ × Space)) := by
  rw [Measure.volume_eq_prod]
  exact (Measure.absolutelyContinuous_of_le Measure.restrict_le_self).prod Measure.AbsolutelyContinuous.rfl

theorem aesm_period {E : Type*} [TopologicalSpace E] {f : ℝ × Space → E}
    (hf : AEStronglyMeasurable f volume) : AEStronglyMeasurable f periodMeasure :=
  hf.mono_ac periodMeasure_ac

theorem iterated_eq {f : ℝ → Space → ℝ} (hf : Integrable (fun z : ℝ × Space => f z.1 z.2) periodMeasure) :
    ∫ σ in Set.Icc (0 : ℝ) 1, ∫ y, f σ y = ∫ z, f z.1 z.2 ∂periodMeasure :=
  (integral_prod _ hf).symm

theorem periodL_eq {f : ℝ → Space → ℝ}
    (hf : AEMeasurable (fun z : ℝ × Space => ENNReal.ofReal (f z.1 z.2)) periodMeasure) :
    periodLIntegral f = ∫⁻ z, ENNReal.ofReal (f z.1 z.2) ∂periodMeasure :=
  (lintegral_prod _ hf).symm

theorem weighted_period_finite {T : ℝ → Space → Space} {C γ : ℝ} (hγ : 5 / 2 < γ)
    (h : ∀ σ y, ‖T σ y‖ ≤ C / (1 + ‖y‖) ^ γ) :
    periodLIntegral (fun σ y => ‖y‖ ^ 2 * ‖T σ y‖ ^ 2) < ⊤ := by
  have hint : Integrable (fun y : Space => C ^ 2 * (1 + ‖y‖) ^ (-(2 * γ - 2))) :=
    (space_weight_integrable (by linarith)).const_mul _
  have hA := hint.lintegral_lt_top
  unfold periodLIntegral
  calc ∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ENNReal.ofReal (‖y‖ ^ 2 * ‖T σ y‖ ^ 2)
      ≤ ∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ENNReal.ofReal (C ^ 2 * (1 + ‖y‖) ^ (-(2 * γ - 2))) := by
        refine lintegral_mono fun σ => lintegral_mono fun y => ENNReal.ofReal_le_ofReal ?_
        exact sq_mul_sq_le_sq_mul_rpow (norm_nonneg y) (norm_nonneg _) (h σ y)
    _ = (∫⁻ y, ENNReal.ofReal (C ^ 2 * (1 + ‖y‖) ^ (-(2 * γ - 2)))) * volume (Set.Icc (0 : ℝ) 1) :=
        setLIntegral_const _ _
    _ < ⊤ := by
        rw [Real.volume_Icc]
        exact ENNReal.mul_lt_top hA ENNReal.ofReal_lt_top

/-- If `WeightedPairingIntegrableHolds` holds, `⟨v, T⟩` is integrable over a period for a
perturbation `v` and `T` with `‖T‖ ≤ C/(1 + ‖y‖)^γ`, `γ > 5/2`. Here `T` is measurable in `(σ, y)`
up to a null set, and the period is `[0, 1] × ℝ³` with `periodMeasure`. -/
theorem pairing_integrable (hA : WeightedPairingIntegrableHolds) {Γ : Set Symmetry} {P : ℝ}
    {v g : ℝ → Space → Space} {G : ℝ → Space → (Space →L[ℝ] Space)}
    {H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)} (hp : IsPerturbation Γ P v G H g)
    {T : ℝ → Space → Space} {C γ : ℝ} (hγ : 5 / 2 < γ)
    (hm : AEStronglyMeasurable (fun z : ℝ × Space => T z.1 z.2) volume)
    (h : ∀ σ y, ‖T σ y‖ ≤ C / (1 + ‖y‖) ^ γ) :
    Integrable (fun z : ℝ × Space => inner ℝ (v z.1 z.2) (T z.1 z.2)) periodMeasure :=
  hA v T G hp.measurable_velocity hp.measurable_gradient hp.weak_gradient hp.sixth_power hp.gradient_finite hm
    (weighted_period_finite hγ h)

theorem abs_matrixPairing_le (A B : Space →L[ℝ] Space) : |matInner A B| ≤ matSq A / 2 + matSq B / 2 := by
  unfold matInner matSq
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  refine (abs_real_inner_le_norm _ _).trans ?_
  nlinarith [sq_nonneg (‖A (unitVector i)‖ - ‖B (unitVector i)‖)]

theorem gradient_integrable {Γ : Set Symmetry} {P : ℝ} {v g : ℝ → Space → Space}
    {G : ℝ → Space → (Space →L[ℝ] Space)} {H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)}
    (hp : IsPerturbation Γ P v G H g) :
    Integrable (fun z : ℝ × Space => matSq (G z.1 z.2)) periodMeasure := by
  have hm : AEStronglyMeasurable (fun z : ℝ × Space => matSq (G z.1 z.2)) periodMeasure :=
    continuous_entrySq.comp_aestronglyMeasurable (aesm_period hp.measurable_gradient)
  have e : periodLIntegral (fun σ y => matSq (G σ y)) =
      ∫⁻ z, ENNReal.ofReal (matSq (G z.1 z.2)) ∂periodMeasure := periodL_eq hm.aemeasurable.ennreal_ofReal
  have hL : ∫⁻ z, ENNReal.ofReal (matSq (G z.1 z.2)) ∂periodMeasure < ⊤ := e ▸ hp.gradient_finite
  exact ⟨hm, (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun z => matSq_nonneg _)).2 hL⟩

theorem matrix_integrable {Γ : Set Symmetry} {P : ℝ} {v g : ℝ → Space → Space}
    {G : ℝ → Space → (Space →L[ℝ] Space)} {H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)}
    (hp : IsPerturbation Γ P v G H g) {M : ℝ → Space → (Space →L[ℝ] Space)} {B β : ℝ} (hβ : 3 / 2 < β)
    (hm : AEStronglyMeasurable (fun z : ℝ × Space => M z.1 z.2) volume)
    (h : ∀ σ y, ‖M σ y‖ ≤ B / (1 + ‖y‖) ^ β) :
    Integrable (fun z : ℝ × Space => matInner (G z.1 z.2) (M z.1 z.2)) periodMeasure := by
  have hG1 : AEStronglyMeasurable (fun z : ℝ × Space => G z.1 z.2) periodMeasure :=
    aesm_period hp.measurable_gradient
  have hStrain : AEStronglyMeasurable (fun z : ℝ × Space => M z.1 z.2) periodMeasure := aesm_period hm
  have hm' : AEStronglyMeasurable (fun z : ℝ × Space => matInner (G z.1 z.2) (M z.1 z.2)) periodMeasure := by
    unfold matInner
    refine Finset.aestronglyMeasurable_fun_sum _ fun i _ => ?_
    exact (hG1.apply_continuousLinearMap _).inner (hStrain.apply_continuousLinearMap _)
  have hw : Integrable (fun z : ℝ × Space => (1 : ℝ) * (B ^ 2 * (1 + ‖z.2‖) ^ (-(2 * β)))) periodMeasure :=
    (integrable_const (1 : ℝ)).mul_prod ((space_weight_integrable (by linarith)).const_mul _)
  have hdom := ((gradient_integrable hp).div_const 2).add (hw.const_mul (3 / 2))
  refine hdom.mono' hm' (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs]
  refine (abs_matrixPairing_le _ _).trans ?_
  have hM := h z.1 z.2
  have hp0 : 0 < 1 + ‖z.2‖ := by positivity
  have h2 : ‖M z.1 z.2‖ ^ 2 ≤ B ^ 2 * (1 + ‖z.2‖) ^ (-(2 * β)) := by
    have e : B ^ 2 * (1 + ‖z.2‖) ^ (-(2 * β)) = (B / (1 + ‖z.2‖) ^ β) ^ 2 := by
      rw [div_pow, ← Real.rpow_natCast ((1 + ‖z.2‖) ^ β), ← Real.rpow_mul hp0.le, Real.rpow_neg hp0.le]
      push_cast
      ring_nf
    rw [e]
    exact pow_le_pow_left₀ (norm_nonneg _) hM 2
  have h3 := matNorm_le (M z.1 z.2)
  simp only [one_mul, Pi.add_apply]
  linarith

end Internal

end AdjointDefect

end Breakdown

/-! ### Lemmas shared by several modules -/

namespace Breakdown

open MeasureTheory Filter Topology in
open scoped ENNReal ContDiff in
/-- Let `f : ℝ → ℝ³ → ℝ` be such that `(σ, y) ↦ f σ y` is almost everywhere strongly measurable on
`ℝ × ℝ³` and `periodLIntegral f < ⊤`. Then for almost every `σ` in `[0, 1]` the lower integral
`∫⁻ y, ENNReal.ofReal (f σ y)` over `ℝ³` is finite. By Tonelli, a finite lower integral over
`[0, 1] × ℝ³` has almost every inner integral finite. -/
theorem ae_slice_finite {f : ℝ → Breakdown.Space → ℝ}
    (hm : AEStronglyMeasurable (fun z : ℝ × Breakdown.Space => f z.1 z.2) volume) (hf : periodLIntegral f < ⊤) :
    ∀ᵐ σ ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), ∫⁻ y, ENNReal.ofReal (f σ y) < ⊤ := by
  have h1 : AEMeasurable (fun z : ℝ × Breakdown.Space => ENNReal.ofReal (f z.1 z.2)) AdjointDefect.Internal.periodMeasure :=
    (AdjointDefect.Internal.aesm_period hm).aemeasurable.ennreal_ofReal
  exact ae_lt_top' h1.lintegral_prod_right' hf.ne

end Breakdown

namespace Breakdown.AdjointDefect.Internal

open MeasureTheory Filter Topology in
open scoped ENNReal ContDiff in
/-- Let `f : ℝ → ℝ³ → ℝ` be nonnegative, with `(σ, y) ↦ f σ y` almost everywhere strongly measurable
on `ℝ × ℝ³` and `periodLIntegral f < ⊤`. Then `(σ, y) ↦ f σ y` is integrable for
`periodMeasure`, the product of Lebesgue measure on `[0, 1]` and Lebesgue measure on `ℝ³`. By
Tonelli, its lower integral for `periodMeasure` is `periodLIntegral f`. -/
theorem period_integrable {f : ℝ → Space → ℝ} (hm : AEStronglyMeasurable (fun z : ℝ × Space => f z.1 z.2) volume)
    (h0 : ∀ σ y, 0 ≤ f σ y) (hf : periodLIntegral f < ⊤) :
    Integrable (fun z : ℝ × Space => f z.1 z.2) periodMeasure := by
  have hm' := aesm_period hm
  refine ⟨hm', (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun z : ℝ × Space => h0 z.1 z.2)).2 ?_⟩
  rw [← periodL_eq hm'.aemeasurable.ennreal_ofReal]
  exact hf

end Breakdown.AdjointDefect.Internal
