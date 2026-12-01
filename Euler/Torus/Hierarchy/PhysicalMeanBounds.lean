/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/HierarchyPhysicalMeanBounds.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Hierarchy.PhaseIndependentNorm
public import Euler.Torus.Hierarchy.PhysicalSolvers

/-!
# The mean correction of each level is bounded by its source, in the norm of the expansion

For a source `S`, the mean `B` that the expansion selects is bounded by the source with one more
derivative: `‖B‖_[n] ≤ C n * D^(p + 2 + 2s) * ‖S‖_[n+1]`.
`TorusEuler.HierarchyTwistedProfile.exists_physicalSolvers_meanSeminormBound` gives `p`, `s₀` and
`C n` for every smooth periodic parent whose flow and derivatives obey bounds in `D ≥ 2`, every
`s ≥ s₀` and the radius `ℓ = (D ^ s)⁻¹`. The source must equal its phase average, and then both
norms reduce to norms in the label. `Euler.Torus.Induction.StageMeanBounds` and
`Euler.Torus.Paper.TruncatedHierarchyBounds` use the bound.

## Motivation

At each level of the expansion the mean equation is solved by the endpoint inverse. How large is
the mean `B_p` that the expansion selects, compared with its source `f̄_p`? This module states
the estimate (5.12) of Proposition 5.2 of the paper (Section 5.3), `‖B‖_[n] ≤ C_n D^C ‖f̄‖_[n+1]`,
for the mean that the ordered expansion actually uses and in the norm `‖·‖_[n]` in which
Theorem 5.6 is proved. The induction over the levels in Theorem 5.6 uses it for the bound
(5.35). In the proof of Theorem 1.1 the bounds of Theorem 5.6 make the residual of each new
approximate solution small.

## The idea

The estimate itself is proved in the folder on the endpoint problem, in a norm that has label
derivatives only. The norm of the expansion also counts phase derivatives, weighted by the
profile width `h`. A mean source and a mean do not depend on the phase, so every term with a
phase derivative vanishes, and the two norms agree for them whatever `h` is. The module
transfers the estimate along this equality. The envelope radius is `ℓ = D^(-s)` for any `s` above
a threshold `s₀`, and the cost is the power `D^(p + 2 + 2s)`.

## Main results

* **all** `TorusEuler.HierarchyTwistedProfile.exists_physicalSolvers_meanSeminormBound`: let `R`
  be a table of nonnegative constants. There are exponents `p`, `s₀` and constants `C n ≥ 0` such
  that the following holds for every parent velocity `U` with flow `X` on `[0, T]`, `0 < T ≤ 1`,
  and every `D ≥ 2` with: `U` smooth and periodic, `‖DₐX‖ ≤ D`, `‖(DₐX)⁻¹‖ ≤ D` and
  `‖Dᵏ U‖ ≤ R n * D ^ k` for `1 ≤ k ≤ n`. For every record `MeanCoefficients` of the coefficients
  of the mean equation whose deformation and strain are those of this flow and whose two bounds
  are at most `D`, every `s ≥ s₀`, every `h` and `n`, and every source `S` that equals its phase
  average, the mean `B` that `physicalSolvers` returns for `S` satisfies
  `‖B‖_[n] ≤ C n * D ^ (p + 2 + 2 * s) * ‖S‖_[n+1]`, with the radius `ℓ = (D ^ s)⁻¹`.

## Relations

The theorem is a corollary of `TorusEuler.HierarchyTwistedProfile.exists_solveMean_labelNormBound`
(`Euler.Torus.Hierarchy.PhysicalSolvers`), the same bound in the label norm, which comes from
`TorusEuler.exists_endpointPhysicalRecoveredMean_parentBound`
(`Euler.Torus.Endpoint.PhysicalMeanEstimate`). The equality of the two norms for a profile
without phase is
`TorusEuler.HierarchyTwistedProfile.unweightedSeminorm_false_eq_labelWordNorm_of_average`
(`Euler.Torus.Hierarchy.PhaseIndependentNorm`). The norm `‖·‖_[n]` is
`TorusEuler.HierarchyTwistedProfile.unweightedSeminorm` (`Euler.Torus.Hierarchy.ActualNorms`).
`TorusEuler.InductiveEulerStage.exists_onSlab_meanSeminormBound` in
`Euler.Torus.Induction.StageMeanBounds` specializes the theorem to the stages of the induction,
with `D` the ninth power of the frequency of the parent, and
`Euler.Torus.Paper.TruncatedHierarchyBounds` uses it for the statement of Theorem 5.6 in the
form of the paper.

## What stays open

The bound is for the mean that the solver selects, not for an arbitrary solution of the mean
equation. The derivative bounds `‖Dᵏ U‖ ≤ R n * D ^ k` for the parent and the bounds for its
deformation are hypotheses; the induction supplies them from the frequency support of the parent
and from (T2) of Theorem 7.1. The exponent `p + 2 + 2s` depends on the exponent `s` of the
radius, where the paper has one absolute exponent for a fixed radius.
-/

@[expose] public section

open Set
open scoped ContDiff

namespace TorusEuler.HierarchyTwistedProfile

noncomputable section

set_option maxHeartbeats 2300000 in
/-- The same physical mean solve used at each level satisfies the one-derivative
estimate in the hierarchy's unweighted mixed seminorm. The phase scale is
arbitrary because both the mean source and the mean output are independent of
the phase.

Statement: for every table `R` of nonnegative constants there are exponents `p`, `s₀` and
constants `C n ≥ 0` with the following property. Let `U` be a smooth periodic velocity with flow
`X` on `[0, T]`, `0 < T ≤ 1`, and let `D ≥ 2` bound the derivative of the flow and of its inverse,
with `‖Dᵏ U‖ ≤ R n * D ^ k` for `1 ≤ k ≤ n`. Let `d` be a record of mean coefficients whose
deformation and strain are those of this flow and whose bounds are at most `D`. Then for every
`s ≥ s₀`, every `h` and `n`, and every source `S` that equals its phase average, the mean `B`
selected by `physicalSolvers` satisfies `‖B‖_[n] ≤ C n * D ^ (p + 2 + 2 * s) * ‖S‖_[n+1]`, in the
norm `unweightedSeminorm` with the radius `ℓ = (D ^ s)⁻¹`.

This is (5.12) of Proposition 5.2 of the paper for the means of the expansion, and the level
bounds of Theorem 5.6 use it through `InductiveEulerStage.exists_onSlab_meanSeminormBound`. The
proof rewrites both norms as label norms, which is allowed because `B` and `S` do not depend on
the phase, and applies `exists_solveMean_labelNormBound`. -/
theorem exists_physicalSolvers_meanSeminormBound (R : ℕ → ℝ) (hR : ∀ n, 0 ≤ R n) :
    ∃ (p s₀ : ℕ) (C : ℕ → ℝ), (∀ n, 0 ≤ C n) ∧
      ∀ {T D : ℝ} {κ₀ : Vec3} {U : Velocity} {X : ℝ → Velocity}
        (hT : 0 < T) (hT₁ : T ≤ 1), 2 ≤ D →
      IsLabelFlowOn U X (Icc 0 T) →
      ContDiffOn ℝ ∞ (Function.uncurry U) (Icc 0 T ×ˢ (univ : Set Vec3)) →
      (∀ t ∈ Icc 0 T, SpatiallyPeriodic (U t)) →
      (∀ t ∈ Icc 0 T, ∀ a, ‖fderiv ℝ (X 0 t) a‖ ≤ D) →
      (∀ t ∈ Icc 0 T, ∀ a, ‖fderiv ℝ (X t 0) (X 0 t a)‖ ≤ D) →
      (∀ n k : ℕ, 1 ≤ k → k ≤ n → ∀ t ∈ Icc 0 T, ∀ x,
        ‖iteratedFDeriv ℝ k (U t) x‖ ≤ R n * D ^ k) →
      ∀ (G M : HierarchyTwistedProfile T κ₀ (Vec3 →L[ℝ] Vec3))
        (κ : HierarchyTwistedProfile T κ₀ Vec3) (d : MeanCoefficients G M),
      d.inverse_bound ≤ D → d.strain_bound ≤ D →
      (∀ t ∈ Icc 0 T, ∀ a, d.deformation (t, toUnitTorus a) = fderiv ℝ (X 0 t) a) →
      (∀ t ∈ Icc 0 T, ∀ a, d.strain (t, toUnitTorus a) = fderiv ℝ (U t) (X 0 t a)) →
      ∀ (osc : TransverseCoefficients M κ) (s : ℕ), s₀ ≤ s →
      ∀ (h : ℝ) (n : ℕ) (S : HierarchyTwistedProfile T κ₀ Vec3)
        (hS : (twistedHierarchyOperators hT G M κ).average S = S),
        let ℓ := (D ^ s)⁻¹
        let solvers := physicalSolvers hT hT₁ G M κ d osc
        unweightedSeminorm False ℓ h n hT (solvers.solveMean S hS).val.B ≤
          C n * D ^ (p + 2 + 2 * s) * unweightedSeminorm False ℓ h (n + 1) hT S := by
  obtain ⟨p, s₀, C, hC, hBound⟩ := exists_solveMean_labelNormBound R hR
  refine ⟨p, s₀, C, hC, ?_⟩
  intro T D κ₀ U X hT hT₁ hD hX hU hUper hF₀ hG₀ hUjets G M κ d hD₀ hLD hF hM osc s hs h n S hS
  let ℓ := (D ^ s)⁻¹
  let out := solveMean hT hT₁ G M κ d S hS
  let B := out.output.B
  change unweightedSeminorm False ℓ h n hT B ≤
    C n * D ^ (p + 2 + 2 * s) * unweightedSeminorm False ℓ h (n + 1) hT S
  rw [unweightedSeminorm_false_eq_labelWordNorm_of_average hT ℓ h n B out.output.average_B,
      unweightedSeminorm_false_eq_labelWordNorm_of_average hT ℓ h (n + 1) S hS]
  exact hBound hT hT₁ hD hX hU hUper hF₀ hG₀ hUjets G M κ d hD₀ hLD hF hM S hS s hs n

end

end TorusEuler.HierarchyTwistedProfile
