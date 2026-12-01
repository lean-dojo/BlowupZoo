/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/EndpointMixedProjectionUniform.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Endpoint.ConcreteProjection
public import Euler.Torus.Endpoint.HalfHolderMultiplierUniform
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# A bound for the mixed projection that does not depend on the duration

For each duration `T > 0` there is a projection on the half-Hölder fields on the torus with values
in `L²(0, T; ℝ³)`: it removes the time mean and projects onto the divergence-free fields.
`TorusEuler.exists_norm_endpointStrongMixedLeray_le` gives one constant `C ≥ 0` that bounds the
operator norm of this projection, `TorusEuler.endpointStrongMixedLeray`, for all `T > 0`. The proof
bounds the Fourier multiplier by its symbol at zero and five derivatives of the symbol on an
annulus, uniformly in `T`. `Euler.Torus.Endpoint.PhysicalInverseCaps` uses the constant in its bound
for the inverse.

## Motivation

The constant `A` of Theorem 4.2 of the paper depends on the parent only through `D₋`, `‖M‖∞` and
the norms of `K` and `Ω`, with an absolute constant and an absolute exponent. In particular it
does not depend on the duration `T ≤ 1` of the time interval. The paper obtains this by scaling
time to the unit interval before it applies Theorem A.1. The Lean proof does not rescale: it
works on `(0, T]` and so has one projection `ℙ𝒬` for each `T`, acting on the Hölder fields with
values in `L²(0, T; ℝ³)`. Is the norm of this projection on the Hölder space bounded by one
constant for all `T > 0`? This module proves that it is. The bound enters the bounds for the
inverse of Theorem 4.2 on the parents of the construction, whose constants are fixed before the
durations of the steps are known.

## The idea

The projection is a Fourier multiplier of order zero whose symbol `r(ξ)` takes values in the
operators on paths: it subtracts the time mean and applies, at each time, the projection
perpendicular to `ξ`. The norm of such a multiplier on the Hölder space is bounded by a
constant, the same for all spaces of values, times a bound for the first five derivatives of
the symbol on the annulus `1/2 ≤ |ξ| ≤ 2`, plus the norm of the symbol at zero. The derivatives
of `r` in `ξ` are those of the projection perpendicular to `ξ`, composed with the subtraction of
the mean, which has norm at most one for every `T`. So the five derivatives are bounded
independently of `T`. At `ξ = 0` the symbol is an orthogonal projection, of norm at most one.
The passage to complex scalars and back does not increase norms.

## Main results

* **lemma** `TorusEuler.exists_norm_endpointStrongMixedLeray_le`: there is a constant `C ≥ 0`
  such that for every `T > 0` the mixed projection `TorusEuler.endpointStrongMixedLeray` at `T`
  has operator norm at most `C` on the Hölder fields on the torus with values in `L²(0, T; ℝ³)`.

## Relations

The bound of a multiplier by its symbol, with a constant independent of the spaces of values,
is `TorusEuler.exists_norm_universal_homogeneousHalfHolderMultiplier_le_mass` together with
`TorusEuler.exists_annularLocalize_mass_universal_le`
(`Euler.Torus.Endpoint.HalfHolderMultiplierUniform`). The bounds for the five derivatives of
the path symbol, uniform in `T`, are `TorusEuler.exists_angularProjection_annular_fiveJets`. The
symbol is `TorusEuler.angularTimeLeray`, a symmetric projection by
`TorusEuler.angularTimeLeray_isSymmetricProjection`. The theorem is used by
`TorusEuler.exists_endpointPhysicalInverseCaps`, where the norm of the projection is a factor
of the constant `TorusEuler.endpointPhysicalInverseBudget` of the bound of order zero.

## What stays open

The constant is not computed. The statement is about the norm of the projection only; the
uniform bound for the inverse of the projected operator is
`TorusEuler.exists_endpointMixedLerayInverse_uniform`.
-/

@[expose] public section

open ContinuousLinearMap MeasureTheory Set UnitAddTorus
open scoped ContDiff

namespace TorusEuler

noncomputable section

/-- The path-valued Leray projection in the spatial half-Hölder norm has a
bound independent of the length of the time slab: there is `C ≥ 0` such that for every `T > 0`
the operator `endpointStrongMixedLeray T`, which removes the time mean and projects onto the
divergence-free fields, has norm at most `C` on the Hölder fields on the torus with values in
`L²(0, T; ℝ³)`. `Euler.Torus.Endpoint.PhysicalInverseCaps` needs the constant before the
duration is chosen. The proof bounds the multiplier by five derivatives of its symbol on an
annulus, which are bounded independently of `T`, and by the norm of the symbol at zero, which is
at most one. -/
theorem exists_norm_endpointStrongMixedLeray_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 0 < T → ‖endpointStrongMixedLeray T‖ ≤ C := by
  -- constants that do not depend on `T`: for the localization, for the multiplier, and for the
  -- five derivatives of the path symbol on the annulus
  obtain ⟨L, hL, hMass⟩ := exists_annularLocalize_mass_universal_le
    dyadicMultiplierCutoff_smooth dyadicMultiplierCutoff_unit dyadicMultiplierCutoff_zero
  obtain ⟨K, hK, hNorm⟩ := exists_norm_universal_homogeneousHalfHolderMultiplier_le_mass
    dyadicMultiplierCutoff_smooth dyadicMultiplierCutoff_unit dyadicMultiplierCutoff_zero
  obtain ⟨J, hJ, _, hTime⟩ := exists_angularProjection_annular_fiveJets
  let C := K * (L * J ^ 5) + 1
  have hJ₀ : 0 ≤ J := zero_le_one.trans hJ
  refine ⟨C, by dsimp [C]; positivity, fun T hT => ?_⟩
  -- the complexified symbol `A` at the duration `T`
  let X := endpointL2Complexification (volume.restrict (Ioc 0 T))
  let A := X.extendOperatorCLM ∘ angularTimeLeray T
  let s : Set Vec3 := {0}ᶜ
  have hs : IsOpen s := isOpen_compl_singleton
  have hA : ContDiffOn ℝ ∞ A s :=
    X.extendOperatorCLM.contDiff.comp_contDiffOn (contDiffOn_angularTimeLeray T)
  have hOp : ‖X.extendOperatorCLM‖ ≤ 1 := by
    apply opNorm_le_bound _ zero_le_one
    intro B
    rw [X.extendOperatorCLM_apply, X.norm_extendOperator, one_mul]
  -- its derivatives up to the order five are bounded by `J ^ 5` on `‖ξ‖ ≥ 1/2`
  have hJet (n : ℕ) (hn : n ≤ 5) (ξ : Vec3) (hlo : 1 / 2 ≤ ‖ξ‖) :
      ‖iteratedFDeriv ℝ n A ξ‖ ≤ J ^ 5 := by
    have hξ : ξ ∈ s := norm_pos_iff.mp ((by norm_num : 0 < (1 / 2 : ℝ)).trans_le hlo)
    have hAt : ContDiffAt ℝ n (angularTimeLeray T) ξ :=
      ((contDiffOn_angularTimeLeray (n := ∞) T).contDiffAt (hs.mem_nhds hξ)).of_le (by simp)
    calc
      _ ≤ ‖X.extendOperatorCLM‖ * ‖iteratedFDeriv ℝ n (angularTimeLeray T) ξ‖ :=
        X.extendOperatorCLM.norm_iteratedFDeriv_comp_left hAt le_rfl
      _ ≤ ‖iteratedFDeriv ℝ n (angularTimeLeray T) ξ‖ :=
        mul_le_of_le_one_left (norm_nonneg _) hOp
      _ ≤ J ^ n := hTime T hT n hn ξ hlo
      _ ≤ J ^ 5 := pow_le_pow_right₀ hJ hn
  have hm : multiplierDerivativeMass (annularLocalize dyadicMultiplierCutoff A) ≤ L * J ^ 5 :=
    hMass hA (pow_nonneg hJ₀ _) (fun n hn ξ hlo _ => hJet n hn ξ hlo)
  -- at the zero frequency the symbol is an orthogonal projection
  have hz : ‖A 0‖ ≤ 1 := by
    change ‖X.extendOperator (angularTimeLeray T 0)‖ ≤ 1
    rw [X.norm_extendOperator]
    exact (isStarProjection_iff_isSymmetricProjection.mpr
      (angularTimeLeray_isSymmetricProjection hT 0)).norm_le
  change ‖realHomogeneousHalfHolderMultiplier X hA‖ ≤ C
  unfold realHomogeneousHalfHolderMultiplier
  refine (norm_realifyHalfHolderMultiplier_le X _).trans ((hNorm hA).trans ?_)
  exact add_le_add (mul_le_mul_of_nonneg_left hm hK) hz

end

end TorusEuler
