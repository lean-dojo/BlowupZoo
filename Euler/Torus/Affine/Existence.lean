/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/AffineExistence.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Affine.LinearFlowExistence
public import Euler.Torus.Affine.Propagation

/-!
# Existence of the wave vector and the amplitude on a closed time interval

The wave equations `k' = -Dᵀ k` and `a' = -D a + (2 k · D a / |k|²) k` have a solution on a whole
closed interval `[l, r]`, for every continuous family `D` of bounded operators of a real Hilbert
space. `TorusEuler.affineWave_exists_Icc` gives the wave vector `k` and the amplitude `a` from data
`k₀ ≠ 0`, `a₀ ≠ 0`, `k₀ · a₀ = 0` at a time of `[l, r]`, and they stay nonzero and perpendicular.
`Euler.Torus.Amplification.Assembly` and `Euler.Torus.Launch.FirstWaveInitialization` take their
waves from it.

## Motivation

Do the wave equations (2.1) of the paper have a solution on a whole prescribed time interval,
for every background and every admissible datum at one time? Lemma 2.1 (Subsection 2.1) is
stated for a given pair of a wave vector `k` and an amplitude `a`, and its proof remarks that
both equations are linear. The construction needs the pair on closed intervals: the first wave
over the stationary shear (Lemma 6.1) and every later wave on its interval of amplification
(Proposition 2.6 and Subsection 6.2) start from such a pair. This module proves that the pair
exists and keeps the three conditions `k ≠ 0`, `a ≠ 0` and `k · a = 0`.

## The idea

Solve the linear equation `k' = -Dᵀ k` with `k(t₀) = k₀` on the interval. Since `k₀ ≠ 0`, the
solution never vanishes. So the coefficient `a ↦ -D a + 2 |k|⁻² (k · D a) k` of the amplitude
equation is a continuous family of bounded operators, and the linear equation for `a` with
`a(t₀) = a₀` has a solution on the interval as well. The propagation statement then gives the
three conditions at all times.

## Main results

* **family** `TorusEuler.affineWave_exists_Icc`: for every real Hilbert space, every continuous
  family `D` of bounded operators on `[l, r]`, every `t₀ ∈ [l, r]`, and all `k₀ ≠ 0`, `a₀ ≠ 0` with
  `k₀ · a₀ = 0`, there are paths `k` and `a` on `[l, r]` with `k(t₀) = k₀` and `a(t₀) = a₀` that
  solve `k' = -Dᵀ k` and `a' = -D a + (2 k · D a / |k|²) k`, and `k ≠ 0`, `a ≠ 0`, `k · a = 0` at
  every time of `[l, r]`.

## Relations

The two linear equations are solved with `TorusEuler.linearODE_exists_Icc_of_mem`
(`Euler.Torus.Affine.LinearFlowExistence`), and `k` is nonzero by
`TorusEuler.linearODE_ne_zero_of_mem` (`Euler.Torus.Affine.LinearFlow`). The coefficient of the
amplitude equation is `TorusEuler.affineWaveAmplitudeOperator`, and the three conditions are
`TorusEuler.affineWave_propagation` (`Euler.Torus.Affine.Propagation`). The theorem supplies the
wave of `Euler.Torus.Amplification.Assembly` and the first wave of
`Euler.Torus.Launch.FirstWaveInitialization`.

## What stays open

The background `D` is only continuous: no trace and no symmetry condition is needed for
existence. The module says nothing about the size of the amplitude. Its growth is the subject
of the folder `Amplification`. Uniqueness of the pair is not stated here. It follows from
`TorusEuler.linearODE_unique_of_mem`.
-/

@[expose] public section

open Set
open scoped InnerProductSpace

namespace TorusEuler

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The affine-wave equations (2.1) admit wave-vector and amplitude paths on the full
closed interval. The paths preserve nonzero perpendicular initial data. Precisely, let `E` be a
real Hilbert space, let `D` be a continuous family of bounded operators of `E` on `[l, r]`, let
`t₀ ∈ [l, r]`, and let `k₀ ≠ 0` and `a₀ ≠ 0` satisfy `⟪k₀, a₀⟫ = 0`. Then there are paths `k` and
`a` with `k t₀ = k₀` and `a t₀ = a₀` that solve `k' = -Dᵀ k` and
`a' = -D a + (2 ⟪k, D a⟫ / ‖k‖²) k` within `[l, r]`, and at every time of `[l, r]` both are
nonzero and `⟪k, a⟫ = 0`. The paper takes the pair of Lemma 2.1 as given. The first wave
(`Euler.Torus.Launch.FirstWaveInitialization`) and the waves of the amplification
(`Euler.Torus.Amplification.Assembly`) start from this theorem. The proof solves the linear
equation for `k`, which never vanishes, then the linear equation for `a` with the coefficient
`affineWaveAmplitudeOperator`, and applies `affineWave_propagation`. -/
theorem affineWave_exists_Icc {D : ℝ → E →L[ℝ] E} {l r t₀ : ℝ} {k₀ a₀ : E}
    (ht₀ : t₀ ∈ Icc l r) (hD : ContinuousOn D (Icc l r))
    (hk₀ : k₀ ≠ 0) (ha₀ : a₀ ≠ 0) (hperp₀ : ⟪k₀, a₀⟫_ℝ = 0) :
    ∃ k a : ℝ → E, k t₀ = k₀ ∧ a t₀ = a₀ ∧
      (∀ t ∈ Icc l r, HasDerivWithinAt k (-((D t).adjoint (k t))) (Icc l r) t) ∧
      (∀ t ∈ Icc l r, HasDerivWithinAt a
        (-((D t) (a t)) + (2 * ⟪k t, D t (a t)⟫_ℝ / ‖k t‖ ^ 2) • k t) (Icc l r) t) ∧
      ∀ t ∈ Icc l r, k t ≠ 0 ∧ a t ≠ 0 ∧ ⟪k t, a t⟫_ℝ = 0 := by
  have hDadj : ContinuousOn (fun t => -(D t).adjoint) (Icc l r) :=
    ((ContinuousLinearMap.adjoint (𝕜 := ℝ)).continuous.comp_continuousOn hD).neg
  obtain ⟨k, hk_init, hk_linear⟩ := linearODE_exists_Icc_of_mem ht₀ hDadj k₀
  have hk_ne₀ : k t₀ ≠ 0 := by rwa [hk_init]
  have hk_ne := linearODE_ne_zero_of_mem ordConnected_Icc ht₀ hDadj hk_linear hk_ne₀
  have hk_cont : ContinuousOn k (Icc l r) := fun t ht => (hk_linear t ht).continuousWithinAt
  have hA := continuousOn_affineWaveAmplitudeOperator hD hk_cont hk_ne
  obtain ⟨a, ha_init, ha_linear⟩ := linearODE_exists_Icc_of_mem ht₀ hA a₀
  have hk (t : ℝ) (ht : t ∈ Icc l r) :
      HasDerivWithinAt k (-((D t).adjoint (k t))) (Icc l r) t := by
    simpa only [neg_apply] using hk_linear t ht
  have ha (t : ℝ) (ht : t ∈ Icc l r) :
      HasDerivWithinAt a
        (-((D t) (a t)) + (2 * ⟪k t, D t (a t)⟫_ℝ / ‖k t‖ ^ 2) • k t) (Icc l r) t := by
    simpa only [affineWaveAmplitudeOperator_apply] using ha_linear t ht
  refine ⟨k, a, hk_init, ha_init, hk, ha,
    affineWave_propagation ordConnected_Icc ht₀ hD hk ha hk_ne₀ ?_ ?_⟩
  · rwa [ha_init]
  · rwa [hk_init, ha_init]

end TorusEuler
