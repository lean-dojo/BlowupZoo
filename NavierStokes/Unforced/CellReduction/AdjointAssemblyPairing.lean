/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CellReduction.AdjointAssemblyStatements
public import NavierStokes.Unforced.CertCell.FormNegativeInverseSquare
import PDE.Analysis.Scalar.Inequalities

/-!
# A field with weak gradient in L² pairs integrably with a field of finite second moment

A field `v` that is in `L⁶` on time slices and has a weak gradient in `L²` over a period pairs
integrably with every field `T` such that `∫₀¹ ∫ |y|² |T|² < ∞`. This is
`Breakdown.AdjointDefect.weightedPairingIntegrable_proof`, a proof of
`WeightedPairingIntegrableHolds`, by `|⟨v, T⟩| ≤ |v|²/|y|² + |y|² |T|²` and Hardy's inequality on
each time slice. `NavierStokes.Unforced.CellReduction.AdjointAssembly`,
`NavierStokes.Unforced.CellReduction.AdjointPotentialBound` and
`NavierStokes.Unforced.CellReduction.AdjointRemainderPlain` use it.

## Motivation

Is `⟨v, T⟩` integrable over a period when `v` is known only through its gradient and `T`
decays? The assembly of the clause `adjoint_defect` and the dual bounds of the remainders need
this. This module proves it. It serves the cell chain, in the step from a cell system to an
extended certificate (question `unforced`).

## The idea

Pointwise `|⟨v, T⟩| ≤ |v|²/|y|² + |y|² |T|²`. On each time slice Hardy's inequality gives
`∫ |v|²/|y|² ≤ 4 ∫ |∇v|²` for `v` in `L⁶` with weak gradient in `L²`. Integration over `[0, 1]`
gives the claim, because `∫₀¹ ∫ |∇v|²` and `∫₀¹ ∫ |y|² |T|²` are finite.

## Main results

* **general lemma** `Breakdown.AdjointDefect.weightedPairingIntegrable_proof`:
  `WeightedPairingIntegrableHolds`. Let `v`, `G` and `T` be measurable in `(σ, y)`. If for
  almost every `σ` the field `G σ` is the weak gradient of `v σ` and `v σ` is in `L⁶`, if
  `∫₀¹ ∫ |G|² < ∞` and `∫₀¹ ∫ |y|² |T|² < ∞`, then `⟨v, T⟩` is integrable on `[0, 1] × ℝ³`.

The module has two further private lemmas.

## Relations

The proposition is `Breakdown.AdjointDefect.WeightedPairingIntegrableHolds` of
`NavierStokes.Unforced.CellReduction.AdjointAssemblyStatements`. Hardy's inequality is
`Breakdown.CertCell.Internal.slice_inverseSquare_lintegral` of
`NavierStokes.Unforced.CertCell.FormNegativeInverseSquare`.
`NavierStokes.Unforced.CellReduction.AdjointAssembly`,
`NavierStokes.Unforced.CellReduction.AdjointPotentialBound` and
`NavierStokes.Unforced.CellReduction.AdjointRemainderPlain` use the result.

## What stays open

Nothing: the lemma is proved in full generality as stated.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory

noncomputable section

namespace Breakdown

namespace AdjointDefect

namespace Internal

private theorem pairing_enorm_le (p q y : Space) (hy : y ≠ 0) :
    ‖inner ℝ p q‖ₑ ≤ ENNReal.ofReal (‖p‖ ^ 2 / ‖y‖ ^ 2) + ENNReal.ofReal (‖y‖ ^ 2 * ‖q‖ ^ 2) := by
  rw [← ofReal_norm, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Real.norm_eq_abs]
  exact (abs_real_inner_le_norm p q).trans
    (mul_le_sq_div_add_mul_sq _ _ _ (norm_nonneg _) (norm_nonneg _) (norm_pos_iff.2 hy))

end Internal

/-- Let `v`, `G` and `T` be measurable in `(σ, y)` up to null sets. If for almost every `σ` the
field `G σ` is the weak gradient of `v σ` and `v σ` is in `L⁶`, and if `∫₀¹ ∫ |G|² < ∞` and
`∫₀¹ ∫ |y|² |T|² < ∞`, then `⟨v, T⟩` is integrable on `[0, 1] × ℝ³`. This is the proposition
`WeightedPairingIntegrableHolds`. -/
theorem weightedPairingIntegrable_proof : WeightedPairingIntegrableHolds := by
  intro v T G hv hG hgrad h6 hE hT hW
  have hμ : ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)).prod (volume : Measure Space)
      = (volume : Measure (ℝ × Space)).restrict (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  have hvμ : AEStronglyMeasurable (fun z : ℝ × Space => v z.1 z.2)
      (((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)).prod (volume : Measure Space)) := by
    rw [hμ]; exact hv.restrict
  have hTμ : AEStronglyMeasurable (fun z : ℝ × Space => T z.1 z.2)
      (((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)).prod (volume : Measure Space)) := by
    rw [hμ]; exact hT.restrict
  refine ⟨hvμ.inner hTμ, ?_⟩
  have hsnd : AEMeasurable (fun z : ℝ × Space => ‖z.2‖ ^ 2)
      (((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)).prod (volume : Measure Space)) :=
    (measurable_snd.norm.pow_const 2).aemeasurable
  have hAm : AEMeasurable (fun z : ℝ × Space => ENNReal.ofReal (‖v z.1 z.2‖ ^ 2 / ‖z.2‖ ^ 2))
      (((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)).prod (volume : Measure Space)) :=
    ENNReal.measurable_ofReal.comp_aemeasurable ((hvμ.norm.aemeasurable.pow_const 2).div hsnd)
  have hBm : AEMeasurable (fun z : ℝ × Space => ENNReal.ofReal (‖z.2‖ ^ 2 * ‖T z.1 z.2‖ ^ 2))
      (((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)).prod (volume : Measure Space)) :=
    ENNReal.measurable_ofReal.comp_aemeasurable (hsnd.mul (hTμ.norm.aemeasurable.pow_const 2))
  have hvs : ∀ᵐ σ, AEStronglyMeasurable (v σ) volume := hv.prodMk_left
  have hGs : ∀ᵐ σ, AEStronglyMeasurable (G σ) volume := hG.prodMk_left
  have hpt : ∀ᵐ σ, ∫⁻ y, ENNReal.ofReal (‖v σ y‖ ^ 2 / ‖y‖ ^ 2)
      ≤ 4 * ∫⁻ y, ENNReal.ofReal (matSq (G σ y)) := by
    filter_upwards [hvs, hGs, hgrad, h6] with σ h1 h2 h3 h4
    exact CertCell.Internal.slice_inverseSquare_lintegral (v σ) (G σ) h1 h2 h3 h4
  have hA : ∫⁻ z, ENNReal.ofReal (‖v z.1 z.2‖ ^ 2 / ‖z.2‖ ^ 2)
      ∂(((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)).prod (volume : Measure Space))
      ≤ 4 * periodLIntegral (fun σ y => matSq (G σ y)) := by
    rw [lintegral_prod _ hAm]
    unfold periodLIntegral
    rw [← lintegral_const_mul' _ _ (by norm_num)]
    exact lintegral_mono_ae (ae_restrict_of_ae hpt)
  have hB : ∫⁻ z, ENNReal.ofReal (‖z.2‖ ^ 2 * ‖T z.1 z.2‖ ^ 2)
      ∂(((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)).prod (volume : Measure Space))
      = periodLIntegral (fun σ y => ‖y‖ ^ 2 * ‖T σ y‖ ^ 2) := by
    rw [lintegral_prod _ hBm]
    rfl
  have h0 : ∀ᵐ z ∂(((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)).prod (volume : Measure Space)),
      z.2 ≠ 0 := by
    rw [ae_iff]
    have hset : {z : ℝ × Space | ¬ z.2 ≠ 0} = Set.univ ×ˢ ({0} : Set Space) := by
      ext z
      simp
    rw [hset, Measure.prod_prod, measure_singleton, mul_zero]
  have hle : ∫⁻ z, ‖inner ℝ (v z.1 z.2) (T z.1 z.2)‖ₑ
      ∂(((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)).prod (volume : Measure Space))
      ≤ ∫⁻ z, ENNReal.ofReal (‖v z.1 z.2‖ ^ 2 / ‖z.2‖ ^ 2)
          + ENNReal.ofReal (‖z.2‖ ^ 2 * ‖T z.1 z.2‖ ^ 2)
      ∂(((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)).prod (volume : Measure Space)) := by
    refine lintegral_mono_ae ?_
    filter_upwards [h0] with z hz
    exact Internal.pairing_enorm_le _ _ _ hz
  rw [lintegral_add_left' hAm, hB] at hle
  have hfinA : 4 * periodLIntegral (fun σ y => matSq (G σ y)) < ⊤ :=
    ENNReal.mul_lt_top (by norm_num) hE
  exact lt_of_le_of_lt hle (ENNReal.add_lt_top.2 ⟨lt_of_le_of_lt hA hfinA, hW⟩)

end AdjointDefect

end Breakdown
