/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Uniqueness.FundSolByParts
public import NavierStokes.Unforced.Uniqueness.FundSolDecay
public import NavierStokes.Unforced.Uniqueness.FundSolEnergyAux

/-!
# The second derivatives of a Newtonian potential have the `L²` norm of the source

To bound the pressure terms of the local energy argument we need the `L²` norm of the second
derivatives of a Newtonian potential, and it equals the `L²` norm of the source. For `g` smooth with
compact support, `Breakdown.FundSol.integral_sum_sq_secondPartial` says
`∫ ∑ᵢⱼ (∂ᵢ∂ⱼ potential g)² = ∫ g²`. The proof integrates by parts twice, which the decay of the
potential allows, and then uses `Δ (potential g) = g`.
`NavierStokes.Unforced.Uniqueness.MixedStress` and `NavierStokes.Unforced.Uniqueness.StressNear` use
the identity.

## Motivation

The pressure terms of the local energy argument are integrals of products of two fields
against second derivatives of a Newtonian potential. To bound them by Cauchy–Schwarz one
needs the `L²` norm of these second derivatives (question `unforced`). This module computes
it, for the uniqueness step of the chain `space`.

## The idea

Let `θ` be the potential of a smooth compactly supported `g`. Its derivatives of order `k`
decay like `(1 + |x|)^(-(k+1))` for `k ≤ 3`, so products of two second derivatives are
integrable and integration by parts over `ℝ³` has no boundary terms. Two integrations by
parts give `∫ (∂ᵢ∂ⱼθ)² = ∫ ∂ᵢ∂ᵢθ ∂ⱼ∂ⱼθ`. Summing over `i` and `j` gives
`∫ ∑ᵢⱼ (∂ᵢ∂ⱼθ)² = ∫ (Δθ)² = ∫ g²`, because `Δθ = g`.

## Main results

* **general lemma** `Breakdown.FundSol.integrable_sum_sq_secondPartial`: for `g` smooth with compact
  support, `∑ᵢⱼ (∂ᵢ∂ⱼ potential g)²` is integrable.
* **general lemma** `Breakdown.FundSol.integral_sum_sq_secondPartial`: for such `g`,
  `∫ ∑ᵢⱼ (∂ᵢ∂ⱼ potential g)² = ∫ g²`.

Seven private lemmas carry out the integrations by parts.

## Relations

The module uses `Breakdown.FundSol.potential_decay` of
`NavierStokes.Unforced.Uniqueness.FundSolDecay`,
`Breakdown.FundSol.scalarSumSecondPartials_potential` of
`NavierStokes.Unforced.Uniqueness.FundSolByParts` and the lemmas on directional derivatives
of `NavierStokes.Unforced.Uniqueness.FundSolEnergyAux`. The identity is used by
`Breakdown.mixed_stress_le` of `NavierStokes.Unforced.Uniqueness.MixedStress` and by
`NavierStokes.Unforced.Uniqueness.StressNear`.

## What stays open

Nothing: the two lemmas are proved in full generality as stated.
-/

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory Set Real

noncomputable section

namespace Breakdown.FundSol

open Internal

private theorem integral_sq_dirDeriv_two {θ : Space → ℝ} (hθ : ContDiff ℝ ∞ θ) {C : ℝ}
    (hC : ∀ k ≤ 3, ∀ x : Space, ‖iteratedFDeriv ℝ k θ x‖ ≤ C * (1 + ‖x‖)⁻¹ ^ (k + 1))
    (i j : Fin 3) :
    ∫ x, dirDeriv (unitVector i) (dirDeriv (unitVector j) θ) x ^ 2 =
      ∫ x, dirDeriv (unitVector i) (dirDeriv (unitVector i) θ) x *
        dirDeriv (unitVector j) (dirDeriv (unitVector j) θ) x := by
  have hu : ContDiff ℝ ∞ (dirDeriv (unitVector j) θ) := contDiff_dirDeriv hθ _
  have hw : ContDiff ℝ ∞ (dirDeriv (unitVector i) (dirDeriv (unitVector j) θ)) :=
    contDiff_dirDeriv hu _
  have hb : ContDiff ℝ ∞ (dirDeriv (unitVector i) (dirDeriv (unitVector i) θ)) :=
    contDiff_dirDeriv (contDiff_dirDeriv hθ _) _
  have hsw : dirDeriv (unitVector i) (dirDeriv (unitVector i) (dirDeriv (unitVector j) θ)) =
      dirDeriv (unitVector j) (dirDeriv (unitVector i) (dirDeriv (unitVector i) θ)) := by
    rw [dirDeriv_dirDeriv_comm hθ (unitVector i) (unitVector j),
      dirDeriv_dirDeriv_comm (contDiff_dirDeriv hθ _) (unitVector i) (unitVector j)]
  have bu : ∀ x, |dirDeriv (unitVector j) θ x| ≤ C * (1 + ‖x‖)⁻¹ ^ 2 := fun x =>
    (abs_dirDeriv_le hθ j x).trans (hC 1 (by norm_num) x)
  have bw : ∀ x, |dirDeriv (unitVector i) (dirDeriv (unitVector j) θ) x| ≤
      C * (1 + ‖x‖)⁻¹ ^ 3 := fun x =>
    (abs_dirDeriv_two_le hθ i j x).trans (hC 2 (by norm_num) x)
  have bb : ∀ x, |dirDeriv (unitVector i) (dirDeriv (unitVector i) θ) x| ≤
      C * (1 + ‖x‖)⁻¹ ^ 3 := fun x =>
    (abs_dirDeriv_two_le hθ i i x).trans (hC 2 (by norm_num) x)
  have bdu : ∀ x, |dirDeriv (unitVector j) (dirDeriv (unitVector j) θ) x| ≤
      C * (1 + ‖x‖)⁻¹ ^ 3 := fun x =>
    (abs_dirDeriv_two_le hθ j j x).trans (hC 2 (by norm_num) x)
  have bdw : ∀ x, |dirDeriv (unitVector i) (dirDeriv (unitVector i)
      (dirDeriv (unitVector j) θ)) x| ≤ C * (1 + ‖x‖)⁻¹ ^ 4 := fun x =>
    (abs_dirDeriv_three_le hθ i i j x).trans (hC 3 le_rfl x)
  have bdb : ∀ x, |dirDeriv (unitVector j) (dirDeriv (unitVector i)
      (dirDeriv (unitVector i) θ)) x| ≤ C * (1 + ‖x‖)⁻¹ ^ 4 := by
    rw [← hsw]; exact bdw
  have cu := hu.continuous
  have cw := hw.continuous
  have cb := hb.continuous
  have cdu := (contDiff_dirDeriv hu (unitVector j)).continuous
  have cdw := (contDiff_dirDeriv hw (unitVector i)).continuous
  have cdb := (contDiff_dirDeriv hb (unitVector j)).continuous
  have e1 : ∫ x, dirDeriv (unitVector j) θ x *
        dirDeriv (unitVector i) (dirDeriv (unitVector i) (dirDeriv (unitVector j) θ)) x =
      - ∫ x, dirDeriv (unitVector i) (dirDeriv (unitVector j) θ) x *
        dirDeriv (unitVector i) (dirDeriv (unitVector j) θ) x :=
    integral_mul_dirDeriv hu hw (unitVector i)
      (integrable_mul_of_decay cw cw (by norm_num) bw bw)
      (integrable_mul_of_decay cu cdw (by norm_num) bu bdw)
      (integrable_mul_of_decay cu cw (by norm_num) bu bw)
  have e2 : ∫ x, dirDeriv (unitVector j) θ x *
        dirDeriv (unitVector j) (dirDeriv (unitVector i) (dirDeriv (unitVector i) θ)) x =
      - ∫ x, dirDeriv (unitVector j) (dirDeriv (unitVector j) θ) x *
        dirDeriv (unitVector i) (dirDeriv (unitVector i) θ) x :=
    integral_mul_dirDeriv hu hb (unitVector j)
      (integrable_mul_of_decay cdu cb (by norm_num) bdu bb)
      (integrable_mul_of_decay cu cdb (by norm_num) bu bdb)
      (integrable_mul_of_decay cu cb (by norm_num) bu bb)
  rw [hsw] at e1
  have e3 : ∫ x, dirDeriv (unitVector i) (dirDeriv (unitVector j) θ) x ^ 2 =
      ∫ x, dirDeriv (unitVector i) (dirDeriv (unitVector j) θ) x *
        dirDeriv (unitVector i) (dirDeriv (unitVector j) θ) x := by
    simp only [sq]
  have e4 : ∫ x, dirDeriv (unitVector i) (dirDeriv (unitVector i) θ) x *
        dirDeriv (unitVector j) (dirDeriv (unitVector j) θ) x =
      ∫ x, dirDeriv (unitVector j) (dirDeriv (unitVector j) θ) x *
        dirDeriv (unitVector i) (dirDeriv (unitVector i) θ) x := by
    simp only [mul_comm]
  rw [e3, e4]
  linarith

private theorem integrable_sq_dirDeriv_two {θ : Space → ℝ} (hθ : ContDiff ℝ ∞ θ) {C : ℝ}
    (hC : ∀ k ≤ 3, ∀ x : Space, ‖iteratedFDeriv ℝ k θ x‖ ≤ C * (1 + ‖x‖)⁻¹ ^ (k + 1))
    (i j k l : Fin 3) :
    Integrable (fun x => dirDeriv (unitVector i) (dirDeriv (unitVector j) θ) x *
      dirDeriv (unitVector k) (dirDeriv (unitVector l) θ) x) :=
  integrable_mul_of_decay (contDiff_dirDeriv (contDiff_dirDeriv hθ _) _).continuous
    (contDiff_dirDeriv (contDiff_dirDeriv hθ _) _).continuous (by norm_num : 4 ≤ 3 + 3)
    (fun x => (abs_dirDeriv_two_le hθ i j x).trans (hC 2 (by norm_num) x))
    (fun x => (abs_dirDeriv_two_le hθ k l x).trans (hC 2 (by norm_num) x))

/-- For `g` smooth with compact support, `∑ᵢⱼ (∂ᵢ∂ⱼ potential g)²` is integrable. -/
theorem integrable_sum_sq_secondPartial {g : Space → ℝ} (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport g) :
    Integrable (fun x => ∑ i, ∑ j, secondPartial (potential g) i j x ^ 2) := by
  obtain ⟨C, hC⟩ := potential_decay hg hc
  have hθ := contDiff_potential hg hc
  refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_
  have h := integrable_sq_dirDeriv_two hθ hC i j i j
  simp only [← sq] at h
  simpa only [secondPartial_eq_dirDeriv hθ] using h

/-- For `g` smooth with compact support, `∫ ∑ᵢⱼ (∂ᵢ∂ⱼ potential g)² = ∫ g²`. -/
theorem integral_sum_sq_secondPartial {g : Space → ℝ} (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport g) :
    ∫ x, ∑ i, ∑ j, secondPartial (potential g) i j x ^ 2 = ∫ x, g x ^ 2 := by
  obtain ⟨C, hC⟩ := potential_decay hg hc
  have hθ := contDiff_potential hg hc
  have hint : ∀ i j, Integrable (fun x =>
      dirDeriv (unitVector i) (dirDeriv (unitVector j) (potential g)) x ^ 2) := by
    intro i j
    have h := integrable_sq_dirDeriv_two hθ hC i j i j
    simpa only [← sq] using h
  have hssp : ∀ x, ∑ i, dirDeriv (unitVector i) (dirDeriv (unitVector i) (potential g)) x =
      g x := by
    intro x
    rw [← scalarSumSecondPartials_potential hg hc x, scalarSumSecondPartials]
    simp only [secondPartial_eq_dirDeriv hθ]
  calc ∫ x, ∑ i, ∑ j, secondPartial (potential g) i j x ^ 2
        = ∫ x, ∑ i, ∑ j, dirDeriv (unitVector i) (dirDeriv (unitVector j) (potential g)) x ^ 2 := by
          simp only [secondPartial_eq_dirDeriv hθ]
    _ = ∑ i, ∑ j, ∫ x, dirDeriv (unitVector i) (dirDeriv (unitVector j) (potential g)) x ^ 2 := by
          rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [integral_finsetSum _ fun j _ => hint i j]
    _ = ∑ i, ∑ j, ∫ x, dirDeriv (unitVector i) (dirDeriv (unitVector i) (potential g)) x *
          dirDeriv (unitVector j) (dirDeriv (unitVector j) (potential g)) x := by
          simp only [integral_sq_dirDeriv_two hθ hC]
    _ = ∫ x, ∑ i, ∑ j, dirDeriv (unitVector i) (dirDeriv (unitVector i) (potential g)) x *
          dirDeriv (unitVector j) (dirDeriv (unitVector j) (potential g)) x := by
          rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
            integrable_sq_dirDeriv_two hθ hC i i j j]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [integral_finsetSum _ fun j _ => integrable_sq_dirDeriv_two hθ hC i i j j]
    _ = ∫ x, g x ^ 2 := by
          congr 1
          funext x
          rw [← Finset.sum_mul_sum, hssp x, sq]

end Breakdown.FundSol
