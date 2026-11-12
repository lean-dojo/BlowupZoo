/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Mean.Harmonic.Regularity.Laplacian
import PDE.Analysis.Calculus.SpaceTime.TimeFirst

import Core.Calculus.Spatial
public import Euler.Analysis.Curl.Div.CurlRecovery
import Mathlib.Analysis.Normed.Group.Bounded
import PDE.FDeriv.PartialDeriv.Support.Iterated

/-!
# Joint spatial jets with compact support

The spatial Laplacian of a jointly smooth family is jointly smooth. For a family supported in a
fixed compact set, every spatial word derivative has uniformly bounded energy on a compact time
interval. Joint smoothness of spatial partials is `ContDiffOn.partialDeriv_snd`
(`Core.Calculus.Spatial`). `Euler.Comparator.Recovery.SpatialJets` applies this to the Laplacian
of a solution in the Clay-type class `Euler.EulerExistenceAndSmoothnessR3` whose vorticity stays
in a compact set.

## Main results

* `EulerComparatorRecovery.joint_scalar_laplacian_contDiffOn`
* `EulerComparatorRecovery.uniform_energy_of_compact_support`
* `EulerComparatorRecovery.iteratedPartialDeriv_energy_uniform_of_compact_support`

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Theorem 1.1.
-/

public section

noncomputable section

open Set MeasureTheory Laplacian EulerMeanHarmonic
open scoped ContDiff Topology

namespace EulerComparatorRecovery

open PDE

/-- The spatial Laplacian of a jointly smooth scalar family is jointly smooth. -/
theorem joint_scalar_laplacian_contDiffOn
    {u : ℝ × ℝ^3 → ℝ} {S : Set ℝ}
    (hu : ContDiffOn ℝ ∞ u (S ×ˢ (univ : Set ℝ^3))) :
    ContDiffOn ℝ ∞ (fun z : ℝ × ℝ^3 ↦ Δ (fun y ↦ u (z.1, y)) z.2)
      (S ×ˢ (univ : Set ℝ^3)) := by
  apply (ContDiffOn.sum (s := Finset.univ) fun i _ ↦
    (hu.partialDeriv_snd (k := ∞) i isOpen_univ (by simp)).partialDeriv_snd (k := ∞) i
      isOpen_univ (by simp)).congr
  intro z hz
  exact laplacian_eq_coordinate_sum _ (hu.contDiff_prodMk_right hz.1) z.2

/-- A family continuous on a compact time-space box and supported in a fixed compact set has
uniformly bounded L² energy on the time interval. -/
private theorem uniform_energy_of_compact_support
    {E : Type*} [NormedAddCommGroup E]
    (f : ℝ × ℝ^3 → E) (T : ℝ) (K : Set ℝ^3) (hK : IsCompact K)
    (hf : ContinuousOn f (Icc (0 : ℝ) T ×ˢ K))
    (hsupport : ∀ t ∈ Icc (0 : ℝ) T, ∀ x ∉ K, f (t, x) = 0) :
    ∃ B : ℝ, ∀ t ∈ Icc (0 : ℝ) T, (∫ x, ‖f (t, x)‖ ^ 2) ≤ B := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn hf
  refine ⟨(max C 0) ^ 2 * volume.real K, ?_⟩
  intro t ht
  have hind : (fun x ↦ ‖f (t, x)‖ ^ 2) =
      K.indicator (fun x ↦ ‖f (t, x)‖ ^ 2) := by
    funext x
    by_cases hx : x ∈ K
    · simp only [indicator_of_mem hx]
    · simp [indicator_of_notMem hx, hsupport t ht x hx]
  rw [hind, integral_indicator hK.measurableSet]
  apply (le_abs_self _).trans
  rw [← Real.norm_eq_abs]
  apply norm_setIntegral_le_of_norm_le_const hK.measure_lt_top
  intro x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) ((hC (t, x) ⟨ht, hx⟩).trans (le_max_left _ _)) 2

/-- Every spatial word derivative of a jointly smooth family with fixed compact support has
uniformly bounded energy on the time interval. -/
theorem iteratedPartialDeriv_energy_uniform_of_compact_support
    (f : ℝ × ℝ^3 → ℝ) (T : ℝ) (K : Set ℝ^3) (hK : IsCompact K)
    (hf : ContDiffOn ℝ ∞ f (Icc (0 : ℝ) T ×ˢ (univ : Set ℝ^3)))
    (hsupport : ∀ t ∈ Icc (0 : ℝ) T, tsupport (fun x ↦ f (t, x)) ⊆ K)
    (word : List (Fin 3)) :
    ∃ B : ℝ, ∀ t ∈ Icc (0 : ℝ) T,
      (∫ x, iteratedPartialDeriv word (fun y ↦ f (t, y)) x ^ 2) ≤ B := by
  obtain ⟨B, hB⟩ := uniform_energy_of_compact_support
    (fun z : ℝ × ℝ^3 ↦ iteratedPartialDeriv word (fun y ↦ f (z.1, y)) z.2)
    T K hK
    ((hf.iteratedPartialDeriv_snd word isOpen_univ (k := 0) (by simp)).continuousOn.mono
      (by intro z hz; exact ⟨hz.1, mem_univ _⟩))
    (by
      intro t ht x hx
      exact image_eq_zero_of_notMem_tsupport (fun hn ↦
        hx (hsupport t ht (tsupport_iteratedPartialDeriv_subset word _ hn))))
  refine ⟨B, fun t ht ↦ ?_⟩
  simpa only [Real.norm_eq_abs, sq_abs] using hB t ht

end EulerComparatorRecovery
