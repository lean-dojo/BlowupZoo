/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Mean.Localization.MollifierLimit
import PDE.FDeriv.Calculus.Convolution
import PDE.Analysis.Calculus.Laplacian.Composition

/-!
# Mollification of weakly harmonic functions

Convolution with a compact smooth kernel moves derivatives onto the kernel, so the Laplacian of
a mollified function is the function paired with the Laplacian of a translated kernel. This is
LeanPDE's `laplacian_convolution_right`. When the kernel support lies in the region of weak
harmonicity, the mollified function is classically harmonic there. The reflection rule for the
Laplacian is LeanPDE's `laplacian_comp_const_sub`.

## Main results

* `convolution_harmonic_at`: mollifying a weakly harmonic function gives a harmonic value.
* `interiorMollifier_harmonic`: the interior mollifications are harmonic on `B_{1/2}`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.3.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 8.
-/

public section

noncomputable section

namespace EulerMeanHarmonic

open MeasureTheory InnerProductSpace Laplacian PDE
open scoped ContDiff Convolution

/-- If `f` is weakly harmonic on `U` and the kernel `y ↦ g(x - y)` is supported in `U`, then `Δ(f ⋆
g)(x) = 0`. -/
private theorem convolution_harmonic_at (U : Set ℝ^3) (f g : ℝ^3 → ℝ)
    (hf : LocallyIntegrable f volume) (hh : ScalarWeakHarmonicOn U f)
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) (x : ℝ^3)
    (hsupport : tsupport (fun y ↦ g (x - y)) ⊆ U) :
    Δ (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x = 0 := by
  have hlap : PDE.laplacian g = Δ g :=
    funext fun _ ↦ (hg.contDiffAt.of_le (by simp)).coordinate_laplacian_eq_laplacian
  change Δ (f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] g) x = 0
  rw [← ((hgc.contDiff_convolution_right _ hf hg).contDiffAt.of_le
    (by simp)).coordinate_laplacian_eq_laplacian,
    laplacian_convolution_right hf hgc (hg.of_le (by simp)), hlap, convolution_def]
  change (∫ y, f y * Δ g (x-y)) = 0
  have hc : HasCompactSupport (fun y ↦ g (x-y)) :=
    hgc.comp_homeomorph (Homeomorph.subLeft x)
  have hs : ContDiff ℝ ∞ (fun y ↦ g (x-y)) :=
    hg.comp (contDiff_const.sub contDiff_id)
  have H := hh (fun y ↦ g (x-y)) hc hs hsupport
  simpa only [laplacian_comp_const_sub] using H

/-- The reflected kernel `y ↦ φ(x - y)` is supported in the closed ball of radius `φ.rOut` about
`x`. -/
private theorem normed_reflected_support (φ : ContDiffBump (0 : ℝ^3)) (x : ℝ^3) :
    tsupport (fun y ↦ φ.normed volume (x-y)) ⊆ Metric.closedBall x φ.rOut := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro y hy
  have hnorm : ‖x-y‖ < φ.rOut := by
    have hy' : x-y ∈ Function.support (φ.normed (volume : Measure ℝ^3)) := hy
    simpa only [φ.support_normed_eq, Metric.mem_ball, dist_zero_right] using hy'
  change ‖y-x‖ ≤ φ.rOut
  rw [norm_sub_rev]
  exact hnorm.le

/-- A weakly harmonic L² function on `B_1`, mollified with a bump of outer radius at most `1/4`, is
harmonic on `B_{1/2}`. -/
private theorem scalarMollification_harmonic (φ : ContDiffBump (0 : ℝ^3))
    (f : ℝ^3 → ℝ) (hf : MemLp f 2 volume)
    (hh : ScalarWeakHarmonicOn (Metric.ball (0 : ℝ^3) 1) f)
    (hr : φ.rOut ≤ 1 / 4) :
    ∀ x ∈ Metric.ball (0 : ℝ^3) (1/2 : ℝ), Δ (scalarMollification φ f) x = 0 := by
  have hflip : (ContinuousLinearMap.lsmul ℝ ℝ).flip = ContinuousLinearMap.lsmul ℝ ℝ := by
    apply ContinuousLinearMap.ext
    intro a
    apply ContinuousLinearMap.ext
    intro b
    exact mul_comm b a
  have heq := convolution_flip (L := ContinuousLinearMap.lsmul ℝ ℝ)
    (μ := (volume : Measure ℝ^3)) (f := f) (g := φ.normed volume)
  rw [hflip] at heq
  change ∀ x ∈ Metric.ball (0 : ℝ^3) (1/2 : ℝ),
    Δ (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x = 0
  rw [heq]
  intro x hx
  apply convolution_harmonic_at (Metric.ball (0 : ℝ^3) 1) f (φ.normed volume)
    (hf.locallyIntegrable (by norm_num)) hh φ.contDiff_normed φ.hasCompactSupport_normed x
  intro y hy
  have hd := normed_reflected_support φ x hy
  have htriangle := dist_triangle y x (0 : ℝ^3)
  simp only [Metric.mem_ball, Metric.mem_closedBall, dist_zero_right] at hx hd htriangle ⊢
  linarith

/-- The interior mollifications of a weakly harmonic L² function on `B_1` are harmonic on `B_{1/2}`.
-/
theorem interiorMollifier_harmonic (f : ℝ^3 → ℝ) (hf : MemLp f 2 volume)
    (hh : ScalarWeakHarmonicOn (Metric.ball (0 : ℝ^3) 1) f) (n : ℕ) :
    ∀ x ∈ Metric.ball (0 : ℝ^3) (1/2 : ℝ),
      Δ (scalarMollification (interiorMollifier n) f) x = 0 :=
  scalarMollification_harmonic (interiorMollifier n) f hf hh (interiorMollifier_rOut_le n)

end EulerMeanHarmonic
