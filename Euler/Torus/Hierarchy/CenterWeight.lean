/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/HierarchyCenterWeight.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Amplification.LocalizedAmplitudeComparison
public import Euler.Torus.Amplification.LocalizedSeed

/-!
# The weight `γ` of a step: the normalized amplitude of the wave at the origin

The weight of a step is `γ(t) = freq^{3/4} |center(t)|`, for the amplitude `center` of the wave at
the origin and its frequency `freq > 0`.
`TorusEuler.LocalizedAmplitude.CenterWaveOn.normalizedWeight` shows that `γ` is continuous with
`0 < γ ≤ 1` on `[t₀, T]` and has a continuous derivative there, for a wave over a continuous path of
matrices with `|center(t)| ≤ freq^{-3/4}`. `Euler.Torus.Induction.LaterStageAssembly` applies it to
the wave selected for a later step.

## Motivation

Against what are the oscillatory corrections of a step measured? Section 5.1 of the paper sets
`γ(t) = λ^{3/4} |a(t, 0)|` on `[t₀, T]`, where `a(t, 0)` is the seed of the selected wave at the
origin and `λ` is the frequency of the wave, with the normalization `max |a(t, 0)| = λ^{-3/4}`.
This module proves the three properties of `γ` that the weighted norms `‖·‖_[n],γ` of Appendix D
and the weighted estimate (5.21) of the transverse equation use: `γ` is continuous and positive,
it is at most one, and it has a continuous time derivative. The weighted norms carry the bounds
for the oscillatory corrections at every step of the construction of Theorem 1.1.

## The idea

The seed at the origin solves a linear differential equation in time, the amplitude equation of
the wave along the velocity gradient of the parent at the origin, and it never vanishes. The norm
of a differentiable curve that does not vanish is differentiable, with derivative
`⟨a, a'⟩ / |a|`, and this derivative is continuous because the right side of the equation is
continuous in time. The bound `γ ≤ 1` is the bound for the peak of the seed, multiplied by
`λ^{3/4}`.

## Main results

* **family** `TorusEuler.LocalizedAmplitude.CenterWaveOn.normalizedWeight`: for every wave at the
  origin on `[t₀, T]` over a continuous path of matrices `M` (a wave vector and a perpendicular
  amplitude `center`, neither of which vanishes, that solve the two wave equations), every
  `freq > 0` and the peak bound `|center(t)| ≤ freq^{-3/4}` on `[t₀, T]`, the function
  `γ(t) = freq^{3/4} |center(t)|` is continuous on `[t₀, T]`, satisfies `0 < γ ≤ 1` there, and has
  at every time of `[t₀, T]` a derivative within the interval that is continuous in time.

## Relations

The record `TorusEuler.LocalizedAmplitude.CenterWaveOn` and the lemma
`TorusEuler.LocalizedAmplitude.norm_hasContinuous_derivative` on the norm of a curve come from
`Euler.Torus.Amplification.LocalizedSeed`. The theorem is applied once, in
`Euler.Torus.Induction.LaterStageAssembly`, to the wave that is selected for a later step
(`TorusEuler.InductiveEulerTip.SelectedLaterInput.centerWeight_properties`). The weight that it
produces is the `γ` of `TorusEuler.HierarchyTwistedProfile.amplitudeSeminorm`, and its derivative
is an input of the weighted bound for the transverse solve in
`Euler.Torus.Hierarchy.TransverseNorms`.

## What stays open

The wave at the origin and its peak bound are inputs. The amplification theorems of the folder
`Amplification` and the selection of the wave in the folder `Induction` supply them. The module
gives no lower bound for `γ` other than positivity. That `γ` is small while the wave is switched
on is a separate estimate of the induction.
-/

@[expose] public section

open Set

namespace TorusEuler.LocalizedAmplitude

/-- The selected central solution supplies the exact time weight and its
continuous slab derivative, with the prescribed peak normalization.

Statement: let `c` be a wave at the origin on `[t₀, T]` over the matrices `M(t)`, with wave vector
`κ` and amplitude `center`, let `M` be continuous on `[t₀, T]`, let `freq > 0` and let
`|center(t)| ≤ freq^{-3/4}` on `[t₀, T]`. Then `γ(t) = freq^{3/4} |center(t)|` is continuous on
`[t₀, T]`, `0 < γ(t) ≤ 1` there, and there is a continuous `dγ` such that `γ` has the derivative
`dγ(t)` within `[t₀, T]` at each of its times. This is the weight of the norms `‖·‖_[n],γ` for the
step that adds this wave. The proof differentiates the norm of the amplitude, which does not
vanish and whose derivative is continuous by its equation, and bounds `γ` by the peak. -/
theorem CenterWaveOn.normalizedWeight
    {M : ℝ → Vec3 →L[ℝ] Vec3} {κ center : ℝ → Vec3} {t₀ T D freq : ℝ}
    (c : CenterWaveOn M κ center t₀ T D) (hf : 0 < freq)
    (hM : ContinuousOn M (Icc t₀ T))
    (hPeak : ∀ t ∈ Icc t₀ T, ‖center t‖ ≤ freq ^ (-(3 / 4) : ℝ)) :
    let γ (t : ℝ) := freq ^ (3 / 4 : ℝ) * ‖center t‖
    ContinuousOn γ (Icc t₀ T) ∧ (∀ t ∈ Icc t₀ T, 0 < γ t ∧ γ t ≤ 1) ∧
      ∃ dγ : ℝ → ℝ, ContinuousOn dγ (Icc t₀ T) ∧
        ∀ t ∈ Icc t₀ T, HasDerivWithinAt γ (dγ t) (Icc t₀ T) t := by
  intro γ
  have hk := HasDerivWithinAt.continuousOn c.covector
  have hc := HasDerivWithinAt.continuousOn c.amplitude
  have hoperator := continuousOn_affineWaveAmplitudeOperator hM hk (fun t ht => (c.nonzero t ht).1)
  obtain ⟨dγ, hdc, hderiv⟩ := norm_hasContinuous_derivative c.amplitude
    (hoperator.clm_apply hc) (fun t ht => (c.nonzero t ht).2.1)
  refine ⟨continuousOn_const.mul hc.norm, ?_, fun t => freq ^ (3 / 4 : ℝ) * dγ t,
    continuousOn_const.mul hdc, fun t ht => (hderiv t ht).const_mul _⟩
  intro t ht
  refine ⟨mul_pos (Real.rpow_pos_of_pos hf _) (norm_pos_iff.mpr (c.nonzero t ht).2.1), ?_⟩
  dsimp [γ]
  calc
    _ ≤ freq ^ (3 / 4 : ℝ) * freq ^ (-(3 / 4) : ℝ) :=
      mul_le_mul_of_nonneg_left (hPeak t ht) (Real.rpow_nonneg hf.le _)
    _ = 1 := by rw [← Real.rpow_add hf, add_neg_cancel, Real.rpow_zero]

end TorusEuler.LocalizedAmplitude
