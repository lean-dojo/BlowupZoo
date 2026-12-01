/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.Cert.CoerciveNodes
public import NavierStokes.Unforced.Cert.ExtendedCoerciveDefsLemmas
public import NavierStokes.Unforced.Cert.StatementLemmas
public import PDE.Analysis.Topology.Limits

/-!
# The weighted energy is continuous along a smooth approximation

The weighted energy is the integral over a period and space of `|tr H|² + w |G|²`, and in the
passage from smooth perturbations to all perturbations it has to converge. The main result is
`Breakdown.Coercive.weightedEnergy_tendsto`: if `0 ≤ w ≤ B`, `∫∫ |Gₙ - G|² → 0` and
`∫∫ |Hₙ - H|² → 0` over a period and space, then `weightedEnergy w Gₙ Hₙ → weightedEnergy w G H`.
`NavierStokes.Unforced.Cert.CoerciveDensityPassage`,
`NavierStokes.Unforced.Cert.CoercivePieceDensityPassage` and
`NavierStokes.Unforced.Cert.ExtendedCoercivePieceDensityPassage` apply it to a smooth approximation
of a perturbation.

## Motivation

In the limit passage from smooth perturbations to all perturbations each term of the multiplier
gap has to converge. This module treats the weighted energy: if the gradients and the second
derivatives converge in `L²` over a period, the weighted energies converge; it serves the
coercive chain and the cell chain (question `unforced`).

## The idea

The weighted energy is the integral over a period and space of `|tr H|² + w |G|²`. For every
`ε > 0`, `|a + b|² ≤ (1 + ε) |a|² + (1 + 1/ε) |b|²`. Applied to `H' = H + (H' - H)` and
`G' = G + (G' - G)`, with `|tr K|² ≤ 3 |K|²` and `0 ≤ w ≤ B`, this bounds the energy density of
`(G', H')` by `(1 + ε)` times that of `(G, H)` plus `(1 + 1/ε)` times
`3 |H' - H|² + B |G' - G|²`, and the same with the two pairs exchanged. Two such bounds for
every `ε`, with the integral of the difference tending to zero, force convergence.

## Main results

* **general lemma** `Breakdown.Coercive.weightedEnergy_tendsto`: let `w` be measurable with
  `0 ≤ w ≤ B`, and let `G`, `H`, `Gₙ`, `Hₙ` be measurable with `∫∫ |G|²` and `∫∫ |tr H|²`
  finite. If `∫∫ |Gₙ - G|² → 0` and `∫∫ |Hₙ - H|² → 0` over a period and space, then
  `weightedEnergy w Gₙ Hₙ → weightedEnergy w G H`.
* **general lemma** `Breakdown.Coercive.Internal.DensityPassageEnergy.energy_point_le`: the
  pointwise bound of the energy density described above.

There are 15 further lemmas: continuity and symmetry of the quadratic expressions, and
elementary properties of the integral over a period.

## Relations

The module uses `Breakdown.weightedEnergy` of `NavierStokes.Unforced.Cert.Statement` and
`Breakdown.Coercive.secondDerivSq` of `NavierStokes.Unforced.Cert.ExtendedCoerciveDefs`.
`NavierStokes.Unforced.Cert.CoerciveDensityPassage`,
`NavierStokes.Unforced.Cert.CoercivePieceDensityPassage` and
`NavierStokes.Unforced.Cert.ExtendedCoercivePieceDensityPassage` apply `weightedEnergy_tendsto`
to a smooth approximation of a perturbation.

The module uses the shared lemma `Breakdown.Coercive.secondTrace_sq_le` of
`NavierStokes.Unforced.Cert.ExtendedCoerciveDefsLemmas`.

The module uses the shared lemmas `PDE.Analysis.tendsto_of_eps_bounds` of
`PDE.Analysis.Topology.Limits`.

## What stays open

Nothing: the lemma is proved as stated.
-/

open PDE.Analysis

@[expose] public section

open scoped ENNReal Topology
open MeasureTheory Filter

namespace Breakdown

namespace Coercive

namespace Internal

namespace DensityPassageEnergy

theorem norm_add_sq_le (a b : Space) {ε : ℝ} (hε : 0 < ε) :
    ‖a + b‖ ^ 2 ≤ (1 + ε) * ‖a‖ ^ 2 + (1 + 1 / ε) * ‖b‖ ^ 2 := by
  have h1 : ‖a + b‖ ≤ ‖a‖ + ‖b‖ := norm_add_le a b
  have h0 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  have key : 2 * ‖a‖ * ‖b‖ ≤ ε * ‖a‖ ^ 2 + (1 / ε) * ‖b‖ ^ 2 := by
    have hnn : 0 ≤ (ε * ‖a‖ - ‖b‖) ^ 2 / ε := div_nonneg (sq_nonneg _) hε.le
    have e : (ε * ‖a‖ - ‖b‖) ^ 2 / ε = ε * ‖a‖ ^ 2 - 2 * ‖a‖ * ‖b‖ + (1 / ε) * ‖b‖ ^ 2 := by
      field_simp
      ring
    linarith
  nlinarith

theorem continuous_secondDerivSq : Continuous (fun K : Space →L[ℝ] Space →L[ℝ] Space => secondDerivSq K) := by
  unfold secondDerivSq
  fun_prop

theorem secondDerivSq_sub_comm (K K' : Space →L[ℝ] Space →L[ℝ] Space) : secondDerivSq (K - K') = secondDerivSq (K' - K) := by
  unfold secondDerivSq
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
  simp only [sub_apply]
  rw [norm_sub_rev]

theorem matSq_sub_comm (L L' : Space →L[ℝ] Space) : matSq (L - L') = matSq (L' - L) := by
  unfold matSq
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [sub_apply]
  rw [norm_sub_rev]

theorem secondDerivTrace_add_sub (K K' : Space →L[ℝ] Space →L[ℝ] Space) :
    secondDerivTrace K' = secondDerivTrace K + secondDerivTrace (K' - K) := by
  unfold secondDerivTrace
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp

theorem matSq_le (L L' : Space →L[ℝ] Space) {ε : ℝ} (hε : 0 < ε) :
    matSq L' ≤ (1 + ε) * matSq L + (1 + 1 / ε) * matSq (L' - L) := by
  unfold matSq
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have := norm_add_sq_le (L (unitVector i)) ((L' - L) (unitVector i)) hε
  simpa using this

/-- A pointwise bound of the energy density `‖secondDerivTrace K'‖² + wy matSq L'` by the density at
`(K, L)` and the difference. For `0 ≤ wy ≤ B` and `ε > 0` it is at most `(1 + ε) (‖secondDerivTrace
K‖² + wy matSq L) + (1 + 1/ε) (3 secondDerivSq (K' - K) + B matSq (L' - L))`. -/
theorem energy_point_le (K K' : Space →L[ℝ] Space →L[ℝ] Space) (L L' : Space →L[ℝ] Space)
    {wy B ε : ℝ} (hw0 : 0 ≤ wy) (hwB : wy ≤ B) (hε : 0 < ε) :
    ‖secondDerivTrace K'‖ ^ 2 + wy * matSq L'
      ≤ (1 + ε) * (‖secondDerivTrace K‖ ^ 2 + wy * matSq L)
        + (1 + 1 / ε) * (3 * secondDerivSq (K' - K) + B * matSq (L' - L)) := by
  have h1 := norm_add_sq_le (secondDerivTrace K) (secondDerivTrace (K' - K)) hε
  rw [← secondDerivTrace_add_sub] at h1
  have h2 := secondTrace_sq_le (K' - K)
  have hf := matSq_le L L' hε
  have hfn := matSq_nonneg (L' - L)
  have hc : 0 ≤ 1 + 1 / ε := by positivity
  have a1 := mul_le_mul_of_nonneg_left hf hw0
  have a2 := mul_le_mul_of_nonneg_right hwB hfn
  have a3 := mul_le_mul_of_nonneg_left a2 hc
  have a4 := mul_le_mul_of_nonneg_left h2 hc
  nlinarith

theorem aem_ofReal {f : ℝ × Space → ℝ} (hf : AEStronglyMeasurable f volume) :
    AEMeasurable (fun z => ENNReal.ofReal (f z)) volume :=
  ENNReal.measurable_ofReal.comp_aemeasurable hf.aemeasurable

theorem periodLIntegral_add_le' {f g : ℝ → Space → ℝ}
    (hf : AEStronglyMeasurable (fun z : ℝ × Space => f z.1 z.2) volume)
    (hg : AEStronglyMeasurable (fun z : ℝ × Space => g z.1 z.2) volume) :
    periodLIntegral (fun σ y => f σ y + g σ y) ≤ periodLIntegral f + periodLIntegral g :=
  by
    rw [gapSup_period_eq_window (f := fun σ y => f σ y + g σ y) (aem_ofReal (hf.add hg)),
      gapSup_period_eq_window (aem_ofReal hf), gapSup_period_eq_window (aem_ofReal hg),
      ← lintegral_add_left' (by rw [← restrict_eq_prod]; exact (aem_ofReal hf).restrict)]
    exact lintegral_mono fun z => ENNReal.ofReal_add_le

end DensityPassageEnergy

end Internal

open Internal.DensityPassageEnergy in
/-- The weighted energy converges when the gradients and the second derivatives converge in `L²`
over a period. Let `w` be measurable with `0 ≤ w ≤ B` and `G`, `H`, `Gₙ`, `Hₙ` measurable with
`∫∫ |G|²` and `∫∫ |tr H|²` finite; if `∫∫ |Gₙ - G|² → 0` and `∫∫ |Hₙ - H|² → 0`, then
`weightedEnergy w Gₙ Hₙ → weightedEnergy w G H`. The proof integrates the pointwise bound
`energy_point_le` in both directions, for every `ε > 0`, and concludes with
`PDE.Analysis.tendsto_of_eps_bounds`. -/
theorem weightedEnergy_tendsto {w : Space → ℝ} {B : ℝ} (hw : Measurable w) (hw0 : ∀ y, 0 ≤ w y)
    (hwB : ∀ y, w y ≤ B) {G : ℝ → Space → (Space →L[ℝ] Space)}
    {H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)} {Gn : ℕ → ℝ → Space → (Space →L[ℝ] Space)}
    {Hn : ℕ → ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)}
    (hG : AEStronglyMeasurable (fun z : ℝ × Space => G z.1 z.2) volume)
    (hH : AEStronglyMeasurable (fun z : ℝ × Space => H z.1 z.2) volume)
    (hGn : ∀ n, AEStronglyMeasurable (fun z : ℝ × Space => Gn n z.1 z.2) volume)
    (hHn : ∀ n, AEStronglyMeasurable (fun z : ℝ × Space => Hn n z.1 z.2) volume)
    (hG2 : periodLIntegral (fun σ y => matSq (G σ y)) < ⊤)
    (hH2 : periodLIntegral (fun σ y => ‖secondDerivTrace (H σ y)‖ ^ 2) < ⊤)
    (hcG : Tendsto (fun n => periodLIntegral (fun σ y => matSq (Gn n σ y - G σ y))) atTop (𝓝 0))
    (hcH : Tendsto (fun n => periodLIntegral (fun σ y => secondDerivSq (Hn n σ y - H σ y))) atTop (𝓝 0)) :
    Tendsto (fun n => weightedEnergy w (Gn n) (Hn n)) atTop (𝓝 (weightedEnergy w G H)) := by
  have hB0 : 0 ≤ B := (hw0 0).trans (hwB 0)
  have mW : AEStronglyMeasurable (fun z : ℝ × Space => w z.2) volume :=
    (hw.comp measurable_snd).aestronglyMeasurable
  have mE : ∀ (G' : ℝ → Space → (Space →L[ℝ] Space)) (H' : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)),
      AEStronglyMeasurable (fun z : ℝ × Space => G' z.1 z.2) volume →
      AEStronglyMeasurable (fun z : ℝ × Space => H' z.1 z.2) volume →
      AEStronglyMeasurable (fun z : ℝ × Space => ‖secondDerivTrace (H' z.1 z.2)‖ ^ 2 + w z.2 * matSq (G' z.1 z.2))
        volume := fun G' H' hG' hH' =>
    (continuous_traceSq.comp_aestronglyMeasurable hH').add
      (mW.mul (continuous_matNorm.comp_aestronglyMeasurable hG'))
  have mD : ∀ n, AEStronglyMeasurable (fun z : ℝ × Space =>
      3 * secondDerivSq (Hn n z.1 z.2 - H z.1 z.2) + B * matSq (Gn n z.1 z.2 - G z.1 z.2)) volume := fun n =>
    (aestronglyMeasurable_const.mul (continuous_secondDerivSq.comp_aestronglyMeasurable ((hHn n).sub hH))).add
      (aestronglyMeasurable_const.mul (continuous_matNorm.comp_aestronglyMeasurable ((hGn n).sub hG)))
  set a := periodLIntegral (fun σ y => ‖secondDerivTrace (H σ y)‖ ^ 2 + w y * matSq (G σ y)) with ha_def
  set D : ℕ → ℝ≥0∞ := fun n => periodLIntegral (fun σ y =>
    3 * secondDerivSq (Hn n σ y - H σ y) + B * matSq (Gn n σ y - G σ y)) with hD_def
  have hfin : a ≠ ⊤ := by
    have h1 : a ≤ periodLIntegral (fun σ y => ‖secondDerivTrace (H σ y)‖ ^ 2 + B * matSq (G σ y)) :=
      periodLIntegral_mono fun σ y => by
        have := mul_le_mul_of_nonneg_right (hwB y) (matSq_nonneg (G σ y))
        linarith
    have h2 := periodLIntegral_add_le' (f := fun σ y => ‖secondDerivTrace (H σ y)‖ ^ 2)
      (g := fun σ y => B * matSq (G σ y)) (continuous_traceSq.comp_aestronglyMeasurable hH)
      (aestronglyMeasurable_const.mul (continuous_matNorm.comp_aestronglyMeasurable hG))
    rw [periodLIntegral_const_mul hB0] at h2
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hH2.ne, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hG2.ne⟩)
      (h1.trans h2)
  have hDt : Tendsto D atTop (𝓝 0) := by
    have hb : Tendsto (fun n => ENNReal.ofReal 3 * periodLIntegral (fun σ y => secondDerivSq (Hn n σ y - H σ y))
        + ENNReal.ofReal B * periodLIntegral (fun σ y => matSq (Gn n σ y - G σ y))) atTop (𝓝 0) := by
      have h3 := (ENNReal.Tendsto.const_mul hcH (Or.inr (ENNReal.ofReal_ne_top (r := 3)))).add
        (ENNReal.Tendsto.const_mul hcG (Or.inr (ENNReal.ofReal_ne_top (r := B))))
      simpa using h3
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb (fun _ => zero_le) fun n => ?_
    have h := periodLIntegral_add_le' (f := fun σ y => 3 * secondDerivSq (Hn n σ y - H σ y))
      (g := fun σ y => B * matSq (Gn n σ y - G σ y))
      (aestronglyMeasurable_const.mul (continuous_secondDerivSq.comp_aestronglyMeasurable ((hHn n).sub hH)))
      (aestronglyMeasurable_const.mul (continuous_matNorm.comp_aestronglyMeasurable ((hGn n).sub hG)))
    rw [periodLIntegral_const_mul (by norm_num), periodLIntegral_const_mul hB0] at h
    exact h
  have key : Tendsto (fun n => periodLIntegral (fun σ y =>
      ‖secondDerivTrace (Hn n σ y)‖ ^ 2 + w y * matSq (Gn n σ y))) atTop (𝓝 a) := by
    refine tendsto_of_eps_bounds hfin hDt (fun ε hε n => ?_) (fun ε hε n => ?_)
    · have h1 := periodLIntegral_mono (a := fun σ y => ‖secondDerivTrace (Hn n σ y)‖ ^ 2 + w y * matSq (Gn n σ y))
        (b := fun σ y => (1 + ε) * (‖secondDerivTrace (H σ y)‖ ^ 2 + w y * matSq (G σ y))
          + (1 + 1 / ε) * (3 * secondDerivSq (Hn n σ y - H σ y) + B * matSq (Gn n σ y - G σ y)))
        fun σ y => energy_point_le _ _ _ _ (hw0 y) (hwB y) hε
      have h2 := periodLIntegral_add_le'
        (f := fun σ y => (1 + ε) * (‖secondDerivTrace (H σ y)‖ ^ 2 + w y * matSq (G σ y)))
        (g := fun σ y => (1 + 1 / ε) * (3 * secondDerivSq (Hn n σ y - H σ y) + B * matSq (Gn n σ y - G σ y)))
        (aestronglyMeasurable_const.mul (mE G H hG hH)) (aestronglyMeasurable_const.mul (mD n))
      rw [periodLIntegral_const_mul (by positivity), periodLIntegral_const_mul (by positivity)] at h2
      exact h1.trans h2
    · have h1 := periodLIntegral_mono (a := fun σ y => ‖secondDerivTrace (H σ y)‖ ^ 2 + w y * matSq (G σ y))
        (b := fun σ y => (1 + ε) * (‖secondDerivTrace (Hn n σ y)‖ ^ 2 + w y * matSq (Gn n σ y))
          + (1 + 1 / ε) * (3 * secondDerivSq (Hn n σ y - H σ y) + B * matSq (Gn n σ y - G σ y)))
        fun σ y => by
          have := energy_point_le (Hn n σ y) (H σ y) (Gn n σ y) (G σ y) (hw0 y) (hwB y) hε
          rwa [secondDerivSq_sub_comm, matSq_sub_comm] at this
      have h2 := periodLIntegral_add_le'
        (f := fun σ y => (1 + ε) * (‖secondDerivTrace (Hn n σ y)‖ ^ 2 + w y * matSq (Gn n σ y)))
        (g := fun σ y => (1 + 1 / ε) * (3 * secondDerivSq (Hn n σ y - H σ y) + B * matSq (Gn n σ y - G σ y)))
        (aestronglyMeasurable_const.mul (mE (Gn n) (Hn n) (hGn n) (hHn n)))
        (aestronglyMeasurable_const.mul (mD n))
      rw [periodLIntegral_const_mul (by positivity), periodLIntegral_const_mul (by positivity)] at h2
      exact h1.trans h2
  exact (ENNReal.tendsto_toReal hfin).comp key

end Coercive

end Breakdown
