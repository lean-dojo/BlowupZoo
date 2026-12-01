/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FreqTr.Statements

/-!
# Integration by parts: the gradient pairing with a test field is the pairing with its Laplacian

For a smooth divergence-free field `f` with decay and a test field `φ`, one integration by parts
moves the gradient from `f` to `φ`: `∫ ∇f : ∇φ = ∫ f · (-Δφ)`. The main result is
`Breakdown.Freq.pairingByParts`, with no hypothesis:
`gradientPairing f φ = fieldPairing f (negSsp φ)` for every decay field `f` and every test field
`φ`. There are no boundary terms because `φ` has compact support.
`NavierStokes.Unforced.FreqTr.Realization` passes it to `Breakdown.Freq.weakInX`.

## Motivation

The weak form of the equations contains `∫ ∇f : ∇φ` for a test field `φ`. To write the weak
form in the space `X` it must become `∫ f · (-Δφ)`. The module proves this integration by
parts for decay fields `f`. It serves the realization of the equations on the Fourier side
(step 1 of the chain; question `unforced`). Every headline chain reaches it.

## The idea

For each direction `v` the function `x ↦ f(x) · ∂ᵥφ(x)` is smooth with compact support, so the
integral of its derivative in the direction `v` is zero. The product rule gives
`∫ ∂ᵥf · ∂ᵥφ = -∫ f · ∂ᵥ∂ᵥφ`. Summing over the three unit vectors gives the claim. No decay
of `f` is needed beyond smoothness, because `φ` has compact support.

## Main results

* **all** `Breakdown.Freq.pairingByParts`: for every decay field `f` and every test field `φ`,
  `gradientPairing f φ = fieldPairing f (negSsp φ)`, that is, `∫ ∇f : ∇φ = ∫ f · (-Δφ)`
  (`PairingByParts`). No hypothesis.
* **general lemma** `Breakdown.Freq.Internal.PairingByParts.coord_ibp`: for smooth `f` and smooth
  `φ` with compact support, `∫ ∂ᵥf · ∂ᵥφ = -∫ f · ∂ᵥ∂ᵥφ`.

## Relations

The pairings `Breakdown.gradientPairing` and `Breakdown.fieldPairing` are defined in
`NavierStokes.Unforced.Base.Realization`. `NavierStokes.Unforced.FreqTr.Realization` passes the
theorem to `Breakdown.Freq.weakInX`. `NavierStokes.Unforced.Cert.SupBoundHalfSsp`,
`NavierStokes.Unforced.CertTorus.BilinTestKernel`, `NavierStokes.Unforced.Weak.SliceIntegrand`
and `NavierStokes.Unforced.Weak.AdvectionByParts` also use the module.

The module uses the shared lemmas `Breakdown.integrable_inner_compact_right` of
`NavierStokes.Unforced.Space.Measure`, and `Breakdown.smooth_dir` and
`Breakdown.iteratedFDeriv_two_eq_fderiv_apply` of `NavierStokes.Unforced.Space.Calculus`.

## What stays open

Nothing: the theorem is proved as stated.
-/

@[expose] public section

open MeasureTheory Set Real
open scoped ENNReal ContDiff

noncomputable section

namespace Breakdown.Freq

namespace Internal.PairingByParts

/-- For smooth `f` and smooth `φ` with compact support, `∫ ∂ᵥf · ∂ᵥφ = -∫ f · ∂ᵥ∂ᵥφ`. -/
theorem coord_ibp {f φ : Space → Space} (hf : ContDiff ℝ ∞ f) (hφs : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) (v : Space) :
    ∫ x, inner ℝ (fderiv ℝ f x v) (fderiv ℝ φ x v) =
      -∫ x, inner ℝ (f x) (fderiv ℝ (fun y => fderiv ℝ φ y v) x v) := by
  have hg := smooth_dir hφs v
  have hgg := smooth_dir hg v
  have hgc : HasCompactSupport (fun y => fderiv ℝ φ y v) := hφc.fderiv_apply (𝕜 := ℝ) v
  have hggc : HasCompactSupport (fun y => fderiv ℝ (fun z => fderiv ℝ φ z v) y v) :=
    hgc.fderiv_apply (𝕜 := ℝ) v
  have key := integral_bilinear_fderiv_right_eq_neg_left_of_integrable
    (μ := volume) (B := innerSL ℝ) (v := v) (f := f) (g := fun y => fderiv ℝ φ y v)
    (integrable_inner_compact_right (smooth_dir hf v).continuous hg.continuous hgc)
    (integrable_inner_compact_right hf.continuous hgg.continuous hggc)
    (integrable_inner_compact_right hf.continuous hg.continuous hgc)
    (fun x _ => (hf.differentiable (by simp)) x)
    (fun x _ => (hg.differentiable (by simp)) x)
  change ∫ x, inner ℝ (f x) (fderiv ℝ (fun y => fderiv ℝ φ y v) x v) =
    -∫ x, inner ℝ (fderiv ℝ f x v) (fderiv ℝ φ x v) at key
  rw [key, neg_neg]

end Internal.PairingByParts

open Internal.PairingByParts in
/-- For every decay field `f` and every test field `φ`,
`gradientPairing f φ = fieldPairing f (negSsp φ)`, that is, `∫ ∇f : ∇φ = ∫ f · (-Δφ)`
(`PairingByParts`). No hypothesis. -/
theorem pairingByParts :
    PairingByParts := by
  intro f φ hf hφ
  obtain ⟨hfs, -, -⟩ := hf
  obtain ⟨hφs, hφc, -⟩ := hφ
  unfold gradientPairing fieldPairing negSsp sumSecondPartialsAt
  simp_rw [iteratedFDeriv_two_eq_fderiv_apply hφs, inner_neg_right, inner_sum]
  rw [integral_finsetSum _ (fun i _ => integrable_inner_compact_right
      (smooth_dir hfs (unitVector i)).continuous
      (smooth_dir hφs (unitVector i)).continuous (hφc.fderiv_apply (𝕜 := ℝ) _)),
    integral_neg, integral_finsetSum _ (fun i _ => integrable_inner_compact_right hfs.continuous
      (smooth_dir (smooth_dir hφs (unitVector i)) (unitVector i)).continuous
      ((hφc.fderiv_apply (𝕜 := ℝ) _).fderiv_apply (𝕜 := ℝ) _)), ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => coord_ibp hfs hφs hφc (unitVector i)

end Breakdown.Freq
