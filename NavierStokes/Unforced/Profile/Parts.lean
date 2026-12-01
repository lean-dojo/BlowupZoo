/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Profile.StatementsField

/-!
# Two integrations by parts against a divergence-free test field

For a smooth field `f` and a smooth scalar `g` on `ℝ³`, without any decay, and a divergence-free
test field `φ` of compact support, `∫ Δf · φ = -∫ ∇f : ∇φ` and `∫ ∇g · φ = 0`.
`Breakdown.sumSecondPartialsPairing_holds` is the first identity, with the right side
`-gradientPairing f φ`, and `Breakdown.gradientPairingZero_holds` is the second.
`NavierStokes.Unforced.Profile.Orbit` passes both to `Breakdown.physicalWeak_holds`, on the way from
the momentum equation to its weak form.

## Motivation

To pass from the momentum equation to the weak form, the terms `∫ Δu · φ` and `∫ ∇p · φ` must
be rewritten for a test field `φ`: the first becomes `-∫ ∇u : ∇φ`, the second vanishes. The
module proves both identities for smooth `u` and `p` without any decay, because `φ` has
compact support. It serves step 1 of the chain, from a profile to an orbit
(question `unforced`). The chains space, torus, weak and cell reach the module.

## The idea

For each coordinate direction `eᵢ`, integration by parts moves one derivative:
`∫ ∂ᵢ∂ᵢf · φ = -∫ ∂ᵢf · ∂ᵢφ`. There is no boundary term since `φ` has compact support. Summing
over `i` gives the first identity. For the gradient, `∫ ∂ᵢg φᵢ = -∫ g ∂ᵢφᵢ`, and the sum over
`i` is `-∫ g div φ = 0` because the test field is divergence free.

## Main results

* **general lemma** `Breakdown.sumSecondPartialsPairing_holds`: for a smooth field `f` and a test
  field `φ`, `∫ Δf · φ = -∫ ∇f : ∇φ`, the right side being `-gradientPairing f φ`
  (`SumSecondPartialsPairing`).
* **general lemma** `Breakdown.gradientPairingZero_holds`: for a smooth scalar function `g` and a
  test field `φ`, `∫ ∇g · φ = 0` (`GradientPairingZero`).

The other eleven declarations are private.

## Relations

The statements are defined in `NavierStokes.Unforced.Profile.StatementsField`; the pairing
`Breakdown.gradientPairing` is defined in `NavierStokes.Unforced.Base.Realization`.
`NavierStokes.Unforced.Profile.Orbit` passes both theorems to `Breakdown.physicalWeak_holds`.

## What stays open

Nothing: both identities are proved for all smooth fields and all test fields.
-/

@[expose] public section

open scoped ContDiff
open MeasureTheory Set Real

noncomputable section

namespace Breakdown

private theorem one_pair {f φ : Space → Space} (hf : ContDiff ℝ ∞ f) (hφ : IsTestField φ) (i : Fin 3) :
    ∫ x, inner ℝ (fderiv ℝ (fun y => fderiv ℝ f y (unitVector i)) x (unitVector i)) (φ x) =
      -∫ x, inner ℝ (fderiv ℝ f x (unitVector i)) (fderiv ℝ φ x (unitVector i)) := by
  obtain ⟨hφs, hφc, -⟩ := hφ
  have hF := smooth_dir hf (unitVector i)
  have hFF := smooth_dir hF (unitVector i)
  have hΦ := smooth_dir hφs (unitVector i)
  have key := integral_bilinear_fderiv_right_eq_neg_left_of_integrable
    (μ := volume) (B := innerSL ℝ) (v := unitVector i)
    (f := fun y => fderiv ℝ f y (unitVector i)) (g := φ)
    (integrable_inner_compact_right hFF.continuous hφs.continuous hφc)
    (integrable_inner_compact_right hF.continuous hΦ.continuous (hφc.fderiv_apply (𝕜 := ℝ) _))
    (integrable_inner_compact_right hF.continuous hφs.continuous hφc)
    (fun x _ => (hF.differentiable (by simp)) x)
    (fun x _ => (hφs.differentiable (by simp)) x)
  change ∫ x, inner ℝ (fderiv ℝ f x (unitVector i)) (fderiv ℝ φ x (unitVector i)) =
    -∫ x, inner ℝ (fderiv ℝ (fun y => fderiv ℝ f y (unitVector i)) x (unitVector i)) (φ x) at key
  rw [key, neg_neg]

private theorem one_grad {g : Space → ℝ} {φ : Space → Space} (hg : ContDiff ℝ ∞ g) (hφs : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) (i : Fin 3) :
    ∫ x, fderiv ℝ g x (unitVector i) * φ x i =
      -∫ x, g x * fderiv ℝ (fun y => φ y i) x (unitVector i) := by
  have hψs := coord_smooth hφs i
  have hψc : HasCompactSupport (fun y => φ y i) :=
    hφc.comp_left (g := fun w : Space => w i) (by simp)
  have key := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := volume) (v := unitVector i) (f := g) (g := fun y => φ y i)
    (integrable_mul_right (smooth_dir_scalar hg _).continuous hψs.continuous hψc)
    (integrable_mul_right hg.continuous (smooth_dir_scalar hψs _).continuous
      (hψc.fderiv_apply (𝕜 := ℝ) _))
    (integrable_mul_right hg.continuous hψs.continuous hψc)
    (fun x _ => (hg.differentiable (by simp)) x)
    (fun x _ => (hψs.differentiable (by simp)) x)
  rw [key, neg_neg]

/-- For a smooth field `f` and a test field `φ`, `∫ Δf · φ = -∫ ∇f : ∇φ`, the right side being
`-gradientPairing f φ` (`SumSecondPartialsPairing`). -/
theorem sumSecondPartialsPairing_holds : SumSecondPartialsPairing := by
  intro f φ hf hφ
  obtain ⟨hφs, hφc, hφd⟩ := hφ
  have hφ : IsTestField φ := ⟨hφs, hφc, hφd⟩
  unfold gradientPairing
  simp_rw [ssp_eq hf, sum_inner]
  rw [integral_finsetSum _ (fun i _ => integrable_inner_compact_right
      (smooth_dir (smooth_dir hf (unitVector i)) (unitVector i)).continuous hφs.continuous hφc),
    integral_finsetSum _ (fun i _ => integrable_inner_compact_right
      (smooth_dir hf (unitVector i)).continuous (smooth_dir hφs (unitVector i)).continuous
      (hφc.fderiv_apply (𝕜 := ℝ) _)), ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => one_pair hf hφ i

/-- For a smooth scalar function `g` and a test field `φ`, `∫ ∇g · φ = 0` (`GradientPairingZero`).
-/
theorem gradientPairingZero_holds : GradientPairingZero := by
  intro g φ hg hφ
  obtain ⟨hφs, hφc, hφd⟩ := hφ
  have hψc : ∀ i : Fin 3, HasCompactSupport (fun y => φ y i) := fun i =>
    hφc.comp_left (g := fun w : Space => w i) (by simp)
  simp_rw [inner_gradientAt]
  rw [integral_finsetSum _ (fun i _ => integrable_mul_right
      (smooth_dir_scalar hg _).continuous (coord_smooth hφs i).continuous (hψc i))]
  simp_rw [one_grad hg hφs hφc]
  rw [Finset.sum_neg_distrib, ← integral_finsetSum _ (fun i _ => integrable_mul_right
      hg.continuous (smooth_dir_scalar (coord_smooth hφs i) _).continuous
      ((hψc i).fderiv_apply (𝕜 := ℝ) _))]
  have hz : (fun x => ∑ i : Fin 3, g x * fderiv ℝ (fun y => φ y i) x (unitVector i)) = fun _ => 0 := by
    funext x
    rw [← Finset.mul_sum]
    simp_rw [coord_dir hφs]
    have := hφd x
    unfold divergenceAt at this
    rw [this, mul_zero]
  rw [hz, integral_zero, neg_zero]

end Breakdown
