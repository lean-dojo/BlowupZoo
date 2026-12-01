/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CellReduction.InstanceStatements
public import NavierStokes.Unforced.Cert.StatementLemmas

/-!
# The pin values of the profile depend continuously on the parameter

For a profile `W` given by shape data, the target of a pin is the pin value
`∫₀¹ ∫ ⟨∇W(q), χ⟩ dy dσ`, and an extended certificate asks that it be continuous in the parameter
`q`. `Breakdown.CellReduction.Instantiation.pinValueContinuous_holds` proves it on a set `S` if `W`
is jointly `C¹`, `‖∇W(q, σ, y)‖ ≤ B/(1 + |y|)²` for `q` in `S`, and `matSq χ` is integrable over a
period. Here `χ` is measurable, and the proof is dominated convergence with a bound independent of
`q`. `Breakdown.CellLayerSystem.extendedCertificate_of_cell_system_condition` passes it to
`Breakdown.CellReduction.Instantiation.instantiation_holds_of_open`.

## Motivation

The clause `target_continuous` of an extended certificate asks that the targets of the pins
be continuous in the parameter. For a profile defined by shape data the target is the pin
value `∫₀¹ ∫ ⟨∇W(q), χ⟩ dy dσ` of the profile. Is it continuous in `q`? This module proves it.
It serves the instantiation of the extended certificate by shape data, a step of the cell
layer (question `unforced`).

## The idea

The integrand `⟨∇W(q, σ, y), χ(σ, y)⟩`, the sum of the inner products of the columns, is
continuous in `q` at each `(σ, y)`, because `W` is jointly `C¹`. It is at most half of
`matSq χ` plus a multiple of `B²/(1 + |y|)⁴`, by `|⟨G, K⟩| ≤ (matSq G + matSq K)/2` and
`matSq G ≤ 3 ‖G‖²`. This bound does not depend on `q` and is integrable over `[0, 1] × ℝ³`.
The theorem of dominated convergence gives the continuity.

## Main results

* **all** `Breakdown.CellReduction.Instantiation.pinValueContinuous_holds`: the proposition
  `PinValueContinuousHolds`: if `W(q, σ, y)` is jointly `C¹`, `‖∇W(q, σ, y)‖ ≤ B/(1 + |y|)²`
  for `q` in a set `S`, and `χ` is measurable with `matSq χ` integrable over a period, then
  `q ↦ pinValue χ (∇W(q))` is continuous on `S`.
* **general lemma** `Breakdown.CellReduction.Instantiation.Internal.abs_columnPairing_le_half`:
  `|matInner G K| ≤ (matSq G + matSq K)/2`.
* **general lemma** `Breakdown.CellReduction.Instantiation.Internal.fderiv_slice_eq`: for a jointly
  `C¹` family `W`, the derivative of `W(q, σ, ·)` at `y` is the joint derivative composed with
  the inclusion of the directions of `y`.
* **definition** `Breakdown.CellReduction.Instantiation.Internal.slicePairing`,
  `Breakdown.CellReduction.Instantiation.Internal.jointField`,
  `Breakdown.CellReduction.Instantiation.Internal.sliceInclusion`: the integrand, the family
  as a function of `(q, σ, y)`, and the inclusion `y ↦ (0, 0, y)`.

There are 3 further lemmas (`matSq` is nonnegative and continuous, `matInner` is continuous).

## Relations

The module imports `NavierStokes.Unforced.CellReduction.InstanceStatements`, which states
`Breakdown.CellReduction.Instantiation.PinValueContinuousHolds`; `Breakdown.pinValue` and
`Breakdown.matSq` are defined in `NavierStokes.Unforced.Cert.Statement`.
`NavierStokes.Unforced.CellReduction.CellLayerBreakdownClosed` passes the result to
`Breakdown.CellReduction.Instantiation.instantiation_holds_of_open`;
`NavierStokes.Unforced.CertTorus.CertificateCorollary` uses it too.

The module uses the shared lemma `Breakdown.matNorm_le` of
`NavierStokes.Unforced.Cert.StatementLemmas`.

## What stays open

Nothing: the statement is proved as stated. The joint smoothness and the decay of the
gradient are hypotheses here; `NavierStokes.Unforced.CellReduction.InstMovedSmooth` and
`NavierStokes.Unforced.CellReduction.InstMovedDecay` prove them for shape data.
-/

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory

noncomputable section

namespace Breakdown

namespace CellReduction

namespace Instantiation

namespace Internal

/-- `|matInner G K| ≤ (matSq G + matSq K)/2`. -/
theorem abs_columnPairing_le_half (G K : Space →L[ℝ] Space) :
    |matInner G K| ≤ (matSq G + matSq K) / 2 := by
  unfold matInner matSq
  calc |∑ i : Fin 3, inner ℝ (G (unitVector i)) (K (unitVector i))|
      ≤ ∑ i : Fin 3, |inner ℝ (G (unitVector i)) (K (unitVector i))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin 3, (‖G (unitVector i)‖ ^ 2 + ‖K (unitVector i)‖ ^ 2) / 2 := by
        gcongr with i
        have h1 := abs_real_inner_le_norm (G (unitVector i)) (K (unitVector i))
        nlinarith [sq_nonneg (‖G (unitVector i)‖ - ‖K (unitVector i)‖)]
    _ = (∑ i : Fin 3, ‖G (unitVector i)‖ ^ 2 + ∑ i : Fin 3, ‖K (unitVector i)‖ ^ 2) / 2 := by
        rw [← Finset.sum_add_distrib, Finset.sum_div]

def sliceInclusion (k : ℕ) : Space →L[ℝ] (Fin k → ℝ) × ℝ × Space :=
  (ContinuousLinearMap.inr ℝ (Fin k → ℝ) (ℝ × Space)).comp (ContinuousLinearMap.inr ℝ ℝ Space)

def jointField {k : ℕ} (W : (Fin k → ℝ) → ℝ → Space → Space) : (Fin k → ℝ) × ℝ × Space → Space :=
  fun z => W z.1 z.2.1 z.2.2

def slicePairing {k : ℕ} (W : (Fin k → ℝ) → ℝ → Space → Space) (χ : ℝ → Space → (Space →L[ℝ] Space))
    (q : Fin k → ℝ) (z : ℝ × Space) : ℝ :=
  matInner ((fderiv ℝ (jointField W) (q, z)).comp (sliceInclusion k)) (χ z.1 z.2)

/-- For a jointly `C¹` family `W`, the derivative of `W(q, σ, ·)` at `y` is the joint derivative
composed with the inclusion of the directions of `y`. -/
theorem fderiv_slice_eq {k : ℕ} (W : (Fin k → ℝ) → ℝ → Space → Space)
    (hW : ContDiff ℝ 1 (jointField W)) (q : Fin k → ℝ) (σ : ℝ) (y : Space) :
    fderiv ℝ (W q σ) y = (fderiv ℝ (jointField W) (q, σ, y)).comp (sliceInclusion k) := by
  have hd := (hW.differentiable one_ne_zero (q, σ, y)).hasFDerivAt
  have hp : HasFDerivAt (fun y' : Space => ((q, σ, y') : (Fin k → ℝ) × ℝ × Space))
      (sliceInclusion k) y :=
    (hasFDerivAt_prodMk_right q (σ, y)).comp y (hasFDerivAt_prodMk_right σ y)
  exact (hd.comp y hp).fderiv

end Internal

open Internal in
/-- If `W(q, σ, y)` is jointly `C¹` and `‖∇W(q, σ, y)‖ ≤ B/(1 + |y|)²` for `q` in a set `S`, then
`q ↦ pinValue χ (∇W(q))` is continuous on `S`. Here `χ` is measurable with `matSq χ` integrable over
a period. This is the proposition `PinValueContinuousHolds`. -/
theorem pinValueContinuous_holds : PinValueContinuousHolds := by
  intro k W χ S B hW hB hχ hfin
  have hW' : ContDiff ℝ 1 (jointField W) := hW
  have hG : ∀ q σ y, fderiv ℝ (W q σ) y = (fderiv ℝ (jointField W) (q, σ, y)).comp (sliceInclusion k) :=
    fun q σ y => fderiv_slice_eq W hW' q σ y
  have hGc : Continuous (fun p : (Fin k → ℝ) × ℝ × Space =>
      (fderiv ℝ (jointField W) p).comp (sliceInclusion k)) :=
    (hW'.continuous_fderiv one_ne_zero).clm_comp continuous_const
  have : IsFiniteMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    isFiniteMeasure_restrict.2 measure_Icc_lt_top.ne
  have hμ : (volume.restrict (Set.Icc (0 : ℝ) 1)).prod (volume : Measure Space) =
      (volume : Measure (ℝ × Space)).restrict (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) := by
    have h := Measure.prod_restrict (μ := (volume : Measure ℝ)) (ν := (volume : Measure Space))
      (Set.Icc (0 : ℝ) 1) Set.univ
    rw [Measure.restrict_univ] at h
    exact h
  have hχμ : AEStronglyMeasurable (fun z : ℝ × Space => χ z.1 z.2)
      ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod (volume : Measure Space)) := by
    rw [hμ]
    exact hχ.restrict
  have hsqm : AEStronglyMeasurable (fun z : ℝ × Space => matSq (χ z.1 z.2))
      ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod (volume : Measure Space)) :=
    continuous_entrySq.comp_aestronglyMeasurable hχμ
  have hsq : Integrable (fun z : ℝ × Space => matSq (χ z.1 z.2))
      ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod (volume : Measure Space)) := by
    have hnn : (0 : ℝ × Space → ℝ) ≤ᵐ[(volume.restrict (Set.Icc (0 : ℝ) 1)).prod (volume : Measure Space)]
        (fun z : ℝ × Space => matSq (χ z.1 z.2)) :=
      Filter.Eventually.of_forall fun z => by
        simp only [Pi.zero_apply]
        exact matSq_nonneg _
    refine ⟨hsqm, (hasFiniteIntegral_iff_ofReal hnn).2 ?_⟩
    rw [lintegral_prod _ hsqm.aemeasurable.ennreal_ofReal]
    unfold periodLIntegral at hfin
    exact hfin
  have hdec : Integrable (fun y : Space => (1 + ‖y‖) ^ (-(4 : ℝ))) (volume : Measure Space) :=
    integrable_one_add_norm (by rw [finrank_euclideanSpace_fin]; norm_num)
  have hb : Integrable (fun z : ℝ × Space =>
      (3 * B ^ 2 * (1 + ‖z.2‖) ^ (-(4 : ℝ)) + matSq (χ z.1 z.2)) / 2)
      ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod (volume : Measure Space)) :=
    (((hdec.comp_snd (volume.restrict (Set.Icc (0 : ℝ) 1))).const_mul (3 * B ^ 2)).add hsq).div_const 2
  have hmeas : ∀ q, AEStronglyMeasurable (slicePairing W χ q)
      ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod (volume : Measure Space)) := fun q => by
    have hc : Continuous (fun z : ℝ × Space => (fderiv ℝ (jointField W) (q, z)).comp (sliceInclusion k)) :=
      hGc.comp (Continuous.prodMk continuous_const continuous_id)
    have h1 : AEStronglyMeasurable (fun z : ℝ × Space => (fderiv ℝ (jointField W) (q, z)).comp (sliceInclusion k))
        ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod (volume : Measure Space)) := hc.aestronglyMeasurable
    have h2 := continuous_matInner.comp_aestronglyMeasurable (h1.prodMk hχμ)
    unfold slicePairing
    exact h2
  have hbound : ∀ q ∈ S, ∀ᵐ z ∂((volume.restrict (Set.Icc (0 : ℝ) 1)).prod (volume : Measure Space)),
      ‖slicePairing W χ q z‖ ≤ (3 * B ^ 2 * (1 + ‖z.2‖) ^ (-(4 : ℝ)) + matSq (χ z.1 z.2)) / 2 := by
    intro q hq
    refine Filter.Eventually.of_forall fun z => ?_
    obtain ⟨σ, y⟩ := z
    have h1 := abs_columnPairing_le_half ((fderiv ℝ (jointField W) (q, σ, y)).comp (sliceInclusion k)) (χ σ y)
    have hn := hB q hq σ y
    rw [hG q σ y] at hn
    have hpos : 0 < 1 + ‖y‖ := by positivity
    have hr : (1 + ‖y‖) ^ (-(4 : ℝ)) = ((1 + ‖y‖) ^ 4)⁻¹ := by
      rw [Real.rpow_neg hpos.le]
      norm_cast
    have hsq2 : ‖(fderiv ℝ (jointField W) (q, σ, y)).comp (sliceInclusion k)‖ ^ 2 ≤
        (B / (1 + ‖y‖) ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hn 2
    have h2 : matSq ((fderiv ℝ (jointField W) (q, σ, y)).comp (sliceInclusion k)) ≤
        3 * B ^ 2 * (1 + ‖y‖) ^ (-(4 : ℝ)) := by
      calc matSq ((fderiv ℝ (jointField W) (q, σ, y)).comp (sliceInclusion k))
          ≤ 3 * ‖(fderiv ℝ (jointField W) (q, σ, y)).comp (sliceInclusion k)‖ ^ 2 :=
            matNorm_le _
        _ ≤ 3 * (B / (1 + ‖y‖) ^ 2) ^ 2 := by gcongr
        _ = 3 * B ^ 2 * (1 + ‖y‖) ^ (-(4 : ℝ)) := by rw [hr, div_pow]; ring
    rw [Real.norm_eq_abs]
    unfold slicePairing
    dsimp only
    linarith
  have hcont : ContinuousOn (fun q => ∫ z, slicePairing W χ q z
      ∂((volume.restrict (Set.Icc (0 : ℝ) 1)).prod (volume : Measure Space))) S := by
    refine continuousOn_of_dominated (fun q _ => hmeas q) hbound hb ?_
    refine Filter.Eventually.of_forall fun z => ?_
    have hc : Continuous (fun q : Fin k → ℝ => (fderiv ℝ (jointField W) (q, z)).comp (sliceInclusion k)) :=
      hGc.comp (Continuous.prodMk continuous_id continuous_const)
    have h3 := (continuous_matInner.comp (hc.prodMk (continuous_const (y := χ z.1 z.2)))).continuousOn (s := S)
    unfold slicePairing
    exact h3
  refine hcont.congr fun q hq => ?_
  have hint : Integrable (slicePairing W χ q)
      ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod (volume : Measure Space)) :=
    hb.mono' (hmeas q) (hbound q hq)
  unfold pinValue
  simp only [hG]
  rw [integral_prod _ hint]
  simp only [slicePairing]

end Instantiation

end CellReduction

end Breakdown
