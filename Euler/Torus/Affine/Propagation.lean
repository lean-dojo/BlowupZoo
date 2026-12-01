/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/AffinePropagation.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Affine.Identities
public import Euler.Torus.Affine.LinearFlow

/-!
# The amplitude equation as a linear equation, and the persistence of transverse data

If the wave vector `k` and the amplitude `a` of a wave are nonzero and perpendicular at one time,
they stay so on the whole interval of times, before and after that time. This is
`TorusEuler.affineWave_propagation`, for solutions of `k' = -Dᵀ k` and
`a' = -D a + (2 k · D a / |k|²) k` over a continuous family `D` of bounded operators of a real
Hilbert space. The amplitude equation is linear in `a`, with the operator
`TorusEuler.affineWaveAmplitudeOperator`, which 27 other modules use. `Euler.Torus.Affine.Existence`
uses the persistence.

## Motivation

If a wave has a nonzero wave vector and a nonzero perpendicular amplitude at one time, does it
keep these properties? This is the second assertion of Lemma 2.1 of the paper (Subsection 2.1).
The frame of a wave in Lemma 2.2 is defined only for such a pair, the strength `σ = |k| |a|` of
its shear must not vanish, and perpendicularity is what makes a wave divergence-free. The seed
of a localized wave on the torus inherits the property along each particle path
(Subsection 3.1). This module proves the assertion on an interval of times.

## The idea

The equation `k' = -Dᵀ k` is linear, so a wave vector that is nonzero at one time is nonzero at
all times. With `k` known and nonzero, the amplitude equation is `a' = -(1 - 2 P_k) D a`, where
`P_k` is the orthogonal projection onto `k`. This is a linear equation with a continuous
coefficient, so the amplitude stays nonzero as well. The pairing `k · a` has the derivative
zero, so it keeps its value zero.

## Main results

* **definition** `TorusEuler.affineWaveAmplitudeOperator`: for an operator `D` and a vector `k`
  of a real inner product space, the operator `a ↦ -D a + (2 k · D a / |k|²) k`. The amplitude
  equation of (2.1) is `a' = affineWaveAmplitudeOperator D k a`.
* **lemma** `TorusEuler.continuousOn_affineWaveAmplitudeOperator`: if `D` and `k` are continuous
  on a set of times and `k` does not vanish there, the operator is continuous in time.
* **family** `TorusEuler.affineWave_propagation`: let `J` be an interval of times, `D` a
  continuous family of bounded operators of a real Hilbert space on `J`, and `(k, a)` a solution
  of `k' = -Dᵀ k`, `a' = -D a + (2 k · D a / |k|²) k` on `J`. If `k ≠ 0`, `a ≠ 0` and `k · a = 0`
  at one time of `J`, then the same holds at all times of `J`, before and after that time.

## Relations

The persistence of nonzero solutions and of the pairing uses
`TorusEuler.linearODE_ne_zero_of_mem` and `TorusEuler.linearODE_unique_of_mem`
(`Euler.Torus.Affine.LinearFlow`), and the derivative of the pairing is
`TorusEuler.hasDerivWithinAt_affineWavePairing_zero` (`Euler.Torus.Affine.Identities`).
`TorusEuler.affineWave_exists_Icc` (`Euler.Torus.Affine.Existence`) and
`TorusEuler.PaperAffine.exactWave` (`Euler.Torus.Paper.AffineStatements`), Lemma 2.1 in the form
of the paper, use `affineWave_propagation`. The operator `affineWaveAmplitudeOperator` is the
right side of the seed equation (3.2) and of the equation for the oscillatory corrections in
`Euler.Torus.Amplification.LocalizedSeed`, `Euler.Torus.Hierarchy.OscillatoryHierarchySolve`
and in the folders `Launch`, `Paper` and `Terminal`.

## What stays open

That a pair `(k, a)` exists is `TorusEuler.affineWave_exists_Icc`. The background `D` is only
continuous: no trace and no symmetry condition is needed. The paper states the persistence for
times after the initial one, and here it holds on the whole interval. No bound for `|k|` or
`|a|` is given: quantitative statements are in the folder `Amplification`.
-/

@[expose] public section

open Set
open scoped InnerProductSpace

namespace TorusEuler

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The linear amplitude operator for a prescribed wave vector:
`affineWaveAmplitudeOperator D k` is the operator `a ↦ -D a + (2 ⟪k, D a⟫ / ‖k‖²) • k`, that is
`-(1 - 2 P_k) D` with `P_k` the orthogonal projection onto `k`. The amplitude equation of (2.1)
and the seed equation (3.2) of the paper are `a' = affineWaveAmplitudeOperator D k a`, a linear
equation in `a` once the wave vector `k` is known. -/
noncomputable def affineWaveAmplitudeOperator (D : E →L[ℝ] E) (k : E) : E →L[ℝ] E :=
  -D + (2 / ‖k‖ ^ 2) • (InnerProductSpace.rankOne ℝ k k).comp D

/-- The value of the amplitude operator on a vector `a` is `-D a + (2 ⟪k, D a⟫ / ‖k‖²) • k`, the
right side of the amplitude equation in (2.1) of the paper. -/
theorem affineWaveAmplitudeOperator_apply (D : E →L[ℝ] E) (k a : E) :
    affineWaveAmplitudeOperator D k a = -(D a) + (2 * ⟪k, D a⟫_ℝ / ‖k‖ ^ 2) • k := by
  simp only [affineWaveAmplitudeOperator, add_apply, neg_apply, smul_apply,
    ContinuousLinearMap.comp_apply, InnerProductSpace.rankOne_apply, smul_smul,
    div_mul_eq_mul_div]

/-- If `D` and `k` are continuous on a set `J` of times and `k` does not vanish on `J`, then
`t ↦ affineWaveAmplitudeOperator (D t) (k t)` is continuous on `J`. So the amplitude equation is
a linear equation with a continuous coefficient, to which the existence and uniqueness theorems
for linear equations apply. The operator is made from `D t`, `k t` and `1 / ‖k t‖²` by
continuous operations. -/
theorem continuousOn_affineWaveAmplitudeOperator {D : ℝ → E →L[ℝ] E} {k : ℝ → E}
    {J : Set ℝ} (hD : ContinuousOn D J) (hk : ContinuousOn k J) (hk_ne : ∀ t ∈ J, k t ≠ 0) :
    ContinuousOn (fun t => affineWaveAmplitudeOperator (D t) (k t)) J := by
  have hRank : ContinuousOn (fun t => InnerProductSpace.rankOne ℝ (k t) (k t)) J :=
    ((InnerProductSpace.rankOne ℝ).continuous.comp_continuousOn hk).clm_apply hk
  have hScale : ContinuousOn (fun t => (2 : ℝ) / ‖k t‖ ^ 2) J :=
    continuousOn_const.div (hk.norm.pow 2)
      (fun t ht => pow_ne_zero 2 (norm_ne_zero_iff.mpr (hk_ne t ht)))
  exact hD.neg.add (hScale.smul (hRank.clm_comp hD))

variable [CompleteSpace E]

/-- Nonzero perpendicular data stay nonzero and perpendicular along solutions of the
affine-wave equations on an interval, including its endpoints when present. Precisely, let `J`
be an interval of times, let `D` be a continuous family of bounded operators of a real Hilbert
space on `J`, and let `k` and `a` solve `k' = -Dᵀ k` and `a' = -D a + (2 ⟪k, D a⟫ / ‖k‖²) k`
within `J`. If `k t₀ ≠ 0`, `a t₀ ≠ 0` and `⟪k t₀, a t₀⟫ = 0` for one `t₀ ∈ J`, then `k t ≠ 0`,
`a t ≠ 0` and `⟪k t, a t⟫ = 0` for all `t ∈ J`, before and after `t₀`. This is the second
assertion of Lemma 2.1 of the paper. The frame of a wave and its strength are defined because
of it, and `affineWave_exists_Icc` and `PaperAffine.exactWave` use it. Both equations are
linear, the second once `k` is known, so solutions that are nonzero at `t₀` stay nonzero, and
the pairing has the derivative zero by `hasDerivWithinAt_affineWavePairing_zero`. -/
theorem affineWave_propagation {D : ℝ → E →L[ℝ] E} {k a : ℝ → E} {J : Set ℝ}
    {t₀ : ℝ} (hJ : J.OrdConnected) (ht₀ : t₀ ∈ J) (hD : ContinuousOn D J)
    (hk : ∀ t ∈ J, HasDerivWithinAt k (-((D t).adjoint (k t))) J t)
    (ha : ∀ t ∈ J, HasDerivWithinAt a
      (-((D t) (a t)) + (2 * ⟪k t, D t (a t)⟫_ℝ / ‖k t‖ ^ 2) • k t) J t)
    (hk₀ : k t₀ ≠ 0) (ha₀ : a t₀ ≠ 0) (hperp₀ : ⟪k t₀, a t₀⟫_ℝ = 0) :
    ∀ t ∈ J, k t ≠ 0 ∧ a t ≠ 0 ∧ ⟪k t, a t⟫_ℝ = 0 := by
  have hDadj : ContinuousOn (fun t => -(D t).adjoint) J :=
    ((ContinuousLinearMap.adjoint (𝕜 := ℝ)).continuous.comp_continuousOn hD).neg
  have hk_ne : ∀ t ∈ J, k t ≠ 0 :=
    linearODE_ne_zero_of_mem hJ ht₀ hDadj
      (fun t ht => by simpa only [neg_apply] using hk t ht) hk₀
  have hk_cont : ContinuousOn k J := fun t ht => (hk t ht).continuousWithinAt
  have hA := continuousOn_affineWaveAmplitudeOperator hD hk_cont hk_ne
  have ha_ne : ∀ t ∈ J, a t ≠ 0 := by
    refine linearODE_ne_zero_of_mem hJ ht₀ hA (fun t ht => ?_) ha₀
    simpa only [affineWaveAmplitudeOperator_apply] using ha t ht
  have hperp : EqOn (fun t => ⟪k t, a t⟫_ℝ) (fun _ => (0 : ℝ)) J :=
    linearODE_unique_of_mem (A := fun _ => 0) hJ ht₀ continuousOn_const
      (fun t ht => by simpa only [zero_apply] using
        hasDerivWithinAt_affineWavePairing_zero (hk_ne t ht) (hk t ht) (ha t ht))
      (fun t _ => by simpa only [zero_apply] using
        hasDerivWithinAt_const t J (0 : ℝ)) hperp₀
  exact fun t ht => ⟨hk_ne t ht, ha_ne t ht, hperp ht⟩

end TorusEuler
