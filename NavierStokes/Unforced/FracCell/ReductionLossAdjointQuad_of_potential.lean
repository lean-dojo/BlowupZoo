/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.ReductionLossDefs
public import NavierStokes.Unforced.FracCert.DefsLemmas

/-!
# The quadratic bound of an adjoint field, from a bound of a Newtonian potential

## Motivation

The fractional certificate has a clause `adjoint_quad`: for each active index `j` and each
parameter `p`, the pairing of the quadratic term `(u·∇)u` of a field with the adjoint field
`ζ_j(p)` is at most a number `adjointQuad j p` times the energy of the field. This module derives
the clause from a pointwise majorant of `|ζ_j(p)|²` whose Newtonian potential is bounded. It
serves the analogue with fractional dissipation, in the reduction of the clauses of the
certificate to conditions of the cell system (question `unforced`).

## The idea

By the statement `KernelPotentialStatement`, if the Newtonian potential of a function `V ≥ 0` is
at most `Λ` at every point, then `∫ V |u|² ≤ Λ ∫ |∇u|²` for every field `u` in `L⁶` with a square
integrable weak gradient `G`. Pointwise `|⟨G u, ζ⟩| ≤ |G| |u| |ζ|`, and by hypothesis
`|ζ|² ≤ w V`, where `w` is the weight of the energy. Young's inequality with a parameter `t > 0`
gives `|⟨G u, ζ⟩| ≤ (t/2) w |G|² + (1/(2t)) V |u|²`. The proof integrates this, applies the
potential bound and `w ≥ w_min`, and takes `t = adjointQuad j p`, which is at least
`√Λ / √w_min` by hypothesis. The result is `adjointQuad j p · ∫ w |G|²`, and `∫ w |G|²` is at
most the energy.

## Main results

* **all** `Breakdown.CellCert.Reduction.adjointQuad_of_potential`: assume
  `KernelPotentialStatement`, and data `d` of a fractional certificate whose weight is
  measurable and lies between `weightMin > 0` and `weightMax`. For each active `j` and each `p`
  in the box let the adjoint field `ζ = d.adjoint j p` be measurable, with
  `|ζ(y)|² ≤ w(y) · V j p y` at every `y`, `KernelBound (V j p) (Λ j p)` and
  `√(Λ j p) / √weightMin ≤ d.adjointQuad j p`. Then for every such `j`, `p` and every field
  `(u, G, H)` of second order, `|∫ ⟨G u, ζ⟩| ≤ d.adjointQuad j p · d.energy G H`.
* **general lemma** `Breakdown.CellCert.Reduction.AdjointQuadInternal.pointwise`: for `t > 0`,
  `w, V, e, n ≥ 0`, `|ip| ≤ √e · n · z` and `z² ≤ w V`:
  `|ip| ≤ (t/2) (w e) + (1/(2t)) (V n²)`.
* **general lemma** `Breakdown.CellCert.Reduction.AdjointQuadInternal.amgm`: for `t > 0`,
  `a b ≤ (t/2) a² + (1/(2t)) b²`.

## Relations

Uses `Breakdown.CellCert.Reduction.KernelPotentialStatement`,
`Breakdown.CellCert.Reduction.KernelBound` and `Breakdown.CellCert.Reduction.IsGradientPair` of
`NavierStokes.Unforced.FracCell.ReductionLossDefs`. `NavierStokes.Unforced.FracCell.FinalChain`
applies the theorem to `Breakdown.CellCert.Reduction.kernelPotential` and obtains the clause
`adjoint_quad` of `Breakdown.CellCert.IsFracCertBase`.

The module uses the shared lemmas `Breakdown.SteadyCert.apply_le` and
`Breakdown.SteadyCert.entrySq_nonneg` of `NavierStokes.Unforced.FracCert.DefsLemmas`.

## What stays open

The majorants `V j p`, their potential bounds `Λ j p` and the inequality between the numbers are
hypotheses. The statement `KernelPotentialStatement` is a hypothesis here; it is proved in
`NavierStokes.Unforced.FracCell.ReductionLossKernelPotential`.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace Breakdown

namespace CellCert

namespace Reduction

open SteadyCert

namespace AdjointQuadInternal

theorem amgm {a b t : ℝ} (ht : 0 < t) : a * b ≤ t / 2 * a ^ 2 + 1 / (2 * t) * b ^ 2 := by
  have h : t / 2 * a ^ 2 + 1 / (2 * t) * b ^ 2 - a * b = (t * a - b) ^ 2 / (2 * t) := by
    field_simp
    ring
  have : 0 ≤ (t * a - b) ^ 2 / (2 * t) := by positivity
  linarith

theorem pointwise {w eS V nu nz ip t : ℝ} (ht : 0 < t) (hw : 0 ≤ w) (hV : 0 ≤ V) (heS : 0 ≤ eS)
    (hnu : 0 ≤ nu) (hip : |ip| ≤ Real.sqrt eS * nu * nz) (hz : nz ^ 2 ≤ w * V) :
    |ip| ≤ t / 2 * (w * eS) + 1 / (2 * t) * (V * nu ^ 2) := by
  have hz' : nz ≤ Real.sqrt w * Real.sqrt V := by
    rw [← Real.sqrt_mul hw]
    exact (le_abs_self _).trans (Real.abs_le_sqrt hz)
  have h1 : |ip| ≤ (Real.sqrt w * Real.sqrt eS) * (Real.sqrt V * nu) := by
    calc |ip| ≤ Real.sqrt eS * nu * nz := hip
      _ ≤ Real.sqrt eS * nu * (Real.sqrt w * Real.sqrt V) :=
        mul_le_mul_of_nonneg_left hz' (mul_nonneg (Real.sqrt_nonneg _) hnu)
      _ = _ := by ring
  have h2 := amgm (a := Real.sqrt w * Real.sqrt eS) (b := Real.sqrt V * nu) ht
  have e1 : (Real.sqrt w * Real.sqrt eS) ^ 2 = w * eS := by
    rw [mul_pow, Real.sq_sqrt hw, Real.sq_sqrt heS]
  have e2 : (Real.sqrt V * nu) ^ 2 = V * nu ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hV]
  rw [e1, e2] at h2
  linarith

end AdjointQuadInternal

open AdjointQuadInternal in
theorem adjointQuad_of_potential (hK : KernelPotentialStatement) {k N : ℕ} (d : FracCertData k N)
    (hw : 0 < d.weightMin) (hlow : ∀ y, d.weightMin ≤ d.weight y) (hmeas : Measurable d.weight)
    (hhigh : ∀ y, d.weight y ≤ d.weightMax) (V : Fin k → (Fin k → ℝ) → Space → ℝ) (Λ : Fin k → (Fin k → ℝ) → ℝ)
    (_hζ : ∀ j ∈ d.activeSet, ∀ p ∈ box d.radius, AEStronglyMeasurable (d.adjoint j p) volume)
    (hV : ∀ j ∈ d.activeSet, ∀ p ∈ box d.radius, ∀ y, ‖d.adjoint j p y‖ ^ 2 ≤ d.weight y * V j p y)
    (hKV : ∀ j ∈ d.activeSet, ∀ p ∈ box d.radius, KernelBound (V j p) (Λ j p))
    (hbound : ∀ j ∈ d.activeSet, ∀ p ∈ box d.radius, Real.sqrt (Λ j p) / Real.sqrt d.weightMin ≤ d.adjointQuad j p) :
    ∀ j ∈ d.activeSet, ∀ p ∈ box d.radius, ∀ u G H, IsSecondOrderField d.order u G H →
      |l2Pair (fun y => G y (u y)) (d.adjoint j p)| ≤ d.adjointQuad j p * d.energy G H := by
  intro j hj p hp u G H hs
  have hpair : IsGradientPair u G :=
    ⟨hs.measurable_velocity, hs.velocity_six, hs.measurable_gradient, hs.gradient_two, hs.weak_gradient⟩
  obtain ⟨hBi, hB⟩ := hK _ _ (hKV j hj p hp) u G hpair
  have hVnn : ∀ y, 0 ≤ V j p y := (hKV j hj p hp).1
  have hS := hs.gradient_two
  have hwnn : ∀ y, 0 ≤ d.weight y := fun y => hw.le.trans (hlow y)
  have hAi : Integrable (fun y => d.weight y * entrySq (G y)) := by
    refine hS.bdd_mul (c := d.weightMax) hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hwnn y)]
    exact hhigh y
  have hS0 : 0 ≤ ∫ y, entrySq (G y) := integral_nonneg fun y => SteadyCert.entrySq_nonneg _
  have hSA : d.weightMin * ∫ y, entrySq (G y) ≤ ∫ y, d.weight y * entrySq (G y) := by
    rw [← integral_const_mul]
    exact integral_mono (hS.const_mul _) hAi fun y => mul_le_mul_of_nonneg_right (hlow y) (SteadyCert.entrySq_nonneg _)
  have hA0 : 0 ≤ ∫ y, d.weight y * entrySq (G y) := le_trans (mul_nonneg hw.le hS0) hSA
  have hQ0 : 0 ≤ d.adjointQuad j p :=
    le_trans (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (hbound j hj p hp)
  have hΛ : Λ j p ≤ d.adjointQuad j p ^ 2 * d.weightMin := by
    rcases le_or_gt (Λ j p) 0 with h | h
    · exact h.trans (mul_nonneg (sq_nonneg _) hw.le)
    · have hsw : 0 < Real.sqrt d.weightMin := Real.sqrt_pos.2 hw
      have h1 : Real.sqrt (Λ j p) ≤ d.adjointQuad j p * Real.sqrt d.weightMin :=
        (div_le_iff₀ hsw).1 (hbound j hj p hp)
      have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
      rw [Real.sq_sqrt h.le, mul_pow, Real.sq_sqrt hw.le] at h2
      exact h2
  have hBQ : (∫ y, V j p y * ‖u y‖ ^ 2) ≤ d.adjointQuad j p ^ 2 * ∫ y, d.weight y * entrySq (G y) := by
    calc (∫ y, V j p y * ‖u y‖ ^ 2) ≤ Λ j p * ∫ y, entrySq (G y) := hB
      _ ≤ (d.adjointQuad j p ^ 2 * d.weightMin) * ∫ y, entrySq (G y) := mul_le_mul_of_nonneg_right hΛ hS0
      _ = d.adjointQuad j p ^ 2 * (d.weightMin * ∫ y, entrySq (G y)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hSA (sq_nonneg _)
  have key : ∀ t : ℝ, 0 < t → |l2Pair (fun y => G y (u y)) (d.adjoint j p)| ≤
      t / 2 * (∫ y, d.weight y * entrySq (G y)) + 1 / (2 * t) * ∫ y, V j p y * ‖u y‖ ^ 2 := by
    intro t ht
    have hgi : Integrable (fun y => t / 2 * (d.weight y * entrySq (G y)) + 1 / (2 * t) * (V j p y * ‖u y‖ ^ 2)) :=
      (hAi.const_mul _).add (hBi.const_mul _)
    have h := norm_integral_le_of_norm_le hgi (Filter.Eventually.of_forall fun y =>
      (show ‖inner ℝ (G y (u y)) (d.adjoint j p y)‖ ≤ _ by
        rw [Real.norm_eq_abs]
        refine pointwise ht (hwnn y) (hVnn y) (SteadyCert.entrySq_nonneg _) (norm_nonneg _) ?_ (hV j hj p hp y)
        exact (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right (SteadyCert.apply_le _ _) (norm_nonneg _))))
    rw [integral_add (hAi.const_mul _) (hBi.const_mul _), integral_const_mul, integral_const_mul] at h
    rw [← Real.norm_eq_abs]
    exact h
  have hT : 0 ≤ ∫ y, ‖secondTrace (H y)‖ ^ 2 := integral_nonneg fun y => sq_nonneg _
  have hmain : |l2Pair (fun y => G y (u y)) (d.adjoint j p)| ≤
      d.adjointQuad j p * ∫ y, d.weight y * entrySq (G y) := by
    rcases hQ0.lt_or_eq with hQp | hQz
    · have h := key _ hQp
      have h2 : 1 / (2 * d.adjointQuad j p) * (∫ y, V j p y * ‖u y‖ ^ 2) ≤
          d.adjointQuad j p / 2 * ∫ y, d.weight y * entrySq (G y) := by
        rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
        nlinarith
      linarith
    · have hB0 : (∫ y, V j p y * ‖u y‖ ^ 2) ≤ 0 := by
        rw [← hQz] at hBQ
        simpa using hBQ
      rw [← hQz, zero_mul]
      refine le_of_not_gt fun hc => ?_
      have hA1 : 0 < (∫ y, d.weight y * entrySq (G y)) + 1 := by linarith
      have ht := div_pos hc hA1
      have h := key _ ht
      have hneg := mul_nonpos_of_nonneg_of_nonpos (le_of_lt (one_div_pos.2 (mul_pos two_pos ht))) hB0
      have hmul := div_mul_cancel₀ |l2Pair (fun y => G y (u y)) (d.adjoint j p)| hA1.ne'
      nlinarith
  calc _ ≤ d.adjointQuad j p * ∫ y, d.weight y * entrySq (G y) := hmain
    _ ≤ d.adjointQuad j p * d.energy G H := by
      refine mul_le_mul_of_nonneg_left ?_ hQ0
      show _ ≤ weightedEnergy d.weight G H
      unfold weightedEnergy
      linarith

end Reduction

end CellCert

end Breakdown
