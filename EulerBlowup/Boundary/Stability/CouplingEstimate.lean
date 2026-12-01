/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Stability.CouplingIdentity
public import EulerBlowup.Boundary.Stability.CouplingCross
public import EulerBlowup.Boundary.Stability.CouplingTail
public import EulerBlowup.Boundary.Stability.LowerComparison

/-!
# The coupling comparison of the inner estimates (the field `coupling`)

## Motivation

When the Euler linearized operator and the Boussinesq operator act on the same state `W₁`, how
far apart are their coupling terms in the norms of the energy? This module puts the four parts
of the answer together (step 4 of the Euler outline, the comparison of Part I, Section 6.4.9
with Section 6.4.4; questions `bb-steps` and `bb-euler`).

## The idea

At the comparison times of a bootstrap history, for every half-plane stream `ψ₁` of `ω₁`, the
difference of the Euler couplings on `W₁` (`eulerCoupling`) and of the Boussinesq couplings
without the strain mode (`planarCoupling`) is `K (δ + ν^{-γ})`-bounded in every `Xᵢ`, for
`γ ≤ 1/32`. On the quadrant the difference is (`exists_couplingDifference_eqOn`)

`𝓛_R(ω₁, η₁) - sourceAdvection Q ψ_D - couplingCross P c Ψ̄ W₁ + couplingTail P χ ν c φ₁ ψ₁`:

* the lower order operator of the velocity remainder, the field `lower`
  (`exists_lowerComparisons`);
* the transport of the truncated profile by the strain-free planar velocity of the stream of
  `D₁ = Ω(ω₁) - ω₁`, an `X₁` source of size `O(σ)` (`exists_isComponentBounded_sourceAdvection`);
* the profile velocity differences in the couplings of `η` and `ξ`
  (`exists_isComponentBounded_couplingCross`);
* the truncation tails, small through `ν` (`exists_isComponentBounded_couplingTail`).

Each term is bounded by its own constant times `σ = δ + ν^{-γ}` above its own threshold. A
bound in `Xᵢ` passes to sums and differences, so the constants are added and the thresholds are
added.

## Main results

* `exists_couplingComparison`: the field `coupling` of `InnerComparisons`. For `γ ≤ 1/32` there
  are `K ≥ 0` and `ν₁ > 0`, chosen before `ν`, `δ`, the history and the time, such that the
  coupling difference is `K (δ + ν^{-γ})`-bounded in every `Xᵢ` (all profiles with `P.Spec`,
  all data and budgets with the bundle, all cutoffs, all histories at their comparison times,
  all half-plane streams of `ω₁`).

## Relations

The four terms are defined in `CouplingTerms.lean` and, for the lower order operator
`lowerOperator`, in `InnerComparisons.lean`. The identity is `exists_couplingDifference_eqOn`
(`CouplingIdentity.lean`). The bounds are `exists_lowerComparisons` (`LowerComparison.lean`),
`exists_isComponentBounded_sourceAdvection` (`CouplingSource.lean`),
`exists_isComponentBounded_couplingCross` (`CouplingCross.lean`) and
`exists_isComponentBounded_couplingTail` (`CouplingTail.lean`). The algebra of
`IsComponentBounded` is in `ComponentBounds.lean`. `exists_innerComparisons`
(`InnerInputs.lean`) uses the result for the field `coupling` of `InnerComparisons`.

## What stays open

Nothing in this module beyond the hypotheses `P.Spec` and the bundle. The constants `K` and `ν₁`
are not computed.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, Sections 6.4.4 and 6.4.9.
-/

@[expose] public noncomputable section

namespace Euler.BoundaryBlowup

open Set Boussinesq Boussinesq.BoundaryBlowup

set_option linter.missingDocs true

variable {P : FrozenProfile} {D : FiniteRankData} {B : Budgets D}

/-- **The coupling comparison** (the field `coupling` of the inner comparisons, Part I,
Section 6.4.9 with Section 6.4.4): for `γ ≤ 1/32` there are `K` and `ν₁` such that for every
`ν ≥ ν₁`, `δ ≤ ν₁⁻¹`, bootstrap history, comparison time and half-plane stream `ψ₁` of `ω₁`, the
difference of the Euler and the Boussinesq couplings on `W₁` is `K (δ + ν^{-γ})`-bounded in every
`Xᵢ`. With it the coupling terms of the Euler equations of `W₁` are the Boussinesq coupling
terms up to an error that the margins of the bootstrap absorb. Proof: on the quadrant the
difference is the sum of four terms (`exists_couplingDifference_eqOn`); each has its own bound,
and the constants and the thresholds are added. -/
theorem exists_couplingComparison (hP : P.Spec) (C : Certificates P D B) {χ : ℝ → ℝ}
    {ν₂ γ : ℝ} (hγ : γ ≤ 1 / 32) :
    ∃ K ν₁, 0 ≤ K ∧ 0 < ν₁ ∧ ∀ ν, ν₁ ≤ ν → ∀ δ, δ ≤ ν₁⁻¹ →
      ∀ (S : SplitHistory) (t : ℝ), S.IsComparisonTime P D χ ν ν₂ δ t →
        ∀ ψ₁, IsHalfPlaneStream (S.remainder t).omega ψ₁ → ∀ i,
          IsComponentBounded ν i
            ((eulerCoupling P (S.scale t) (truncatedProfile P χ ν) (S.profileStream t)
                (S.remainderStream t) (S.remainder t) -
              planarCoupling P (S.remainder t) ψ₁).component i)
            (K * (δ + ν ^ (-γ))) := by
  obtain ⟨νe, hνe, heq⟩ := exists_couplingDifference_eqOn (χ := χ) (ν₂ := ν₂) hP C
  obtain ⟨K₁, n₁, hK₁, hn₁, hlow, -⟩ :=
    exists_lowerComparisons (χ := χ) (B := B) (ν₂ := ν₂) (γ := γ) hP C
  obtain ⟨K₂, n₂, hK₂, hn₂, hsrc⟩ :=
    exists_isComponentBounded_sourceAdvection (χ := χ) (ν₂ := ν₂) (γ := γ) hP C
  obtain ⟨K₃, n₃, hK₃, hn₃, hcr⟩ :=
    exists_isComponentBounded_couplingCross (χ := χ) (ν₂ := ν₂) hP C hγ
  obtain ⟨K₄, n₄, hK₄, hn₄, htl⟩ :=
    exists_isComponentBounded_couplingTail (χ := χ) (ν₂ := ν₂) hP C hγ
  have p₁ : 0 < n₁ := one_pos.trans_le hn₁
  set ν₁ := νe + n₁ + n₂ + n₃ + n₄ with hν₁
  refine ⟨K₁ + K₂ + K₃ + K₄, ν₁, by positivity, by positivity,
    fun ν hν δ hδ S t ht ψ₁ hψ₁ i ↦ ?_⟩
  have hδν : ∀ n, 0 < n → n ≤ ν₁ → n ≤ ν ∧ δ ≤ n⁻¹ := fun n h0 hn ↦
    ⟨hn.trans hν, hδ.trans (inv_anti₀ h0 hn)⟩
  obtain ⟨e1, e2⟩ := hδν νe hνe (by linarith)
  obtain ⟨l1, l2⟩ := hδν n₁ p₁ (by linarith)
  obtain ⟨s1, s2⟩ := hδν n₂ hn₂ (by linarith)
  obtain ⟨c1, c2⟩ := hδν n₃ hn₃ (by linarith)
  obtain ⟨t1, t2⟩ := hδν n₄ hn₄ (by linarith)
  have hsum := (((hlow ν l1 δ l2 S t ht i).sub (hsrc ν s1 δ s2 S t ht i)).sub
    (hcr ν c1 δ c2 S t ht i)).add (htl ν t1 δ t2 S t ht ψ₁ hψ₁ i)
  refine (hsum.congr fun x hx ↦ ?_).mono (le_of_eq (by ring))
  rw [heq ν e1 δ e2 S t ht ψ₁ hψ₁ i hx]
  simp only [PerturbationState.add_component, PerturbationState.sub_component, Pi.add_apply,
    Pi.sub_apply]

end Euler.BoundaryBlowup
