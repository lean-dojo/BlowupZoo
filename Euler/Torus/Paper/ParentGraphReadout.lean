/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/PaperParentGraphReadout.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Paper.GraphReadout
public import Euler.Torus.Paper.PhysicalParentInputs

/-!
# Lemma 5.7 over a truncated parent: from profile norms to Eulerian norms

## Motivation

What does a bound for a profile give for the Eulerian field that the profile represents?
The expansion of Section 5 is estimated in the norms of Appendix D for profiles, which are
functions of the time, the label and the phase. The velocity and the residual of the new
approximate solution are the profiles read at the label `a = X⁻¹(t, x)` and the phase `s = k·a`.
Lemma 5.7 of the paper (Subsection 5.6) converts the bounds: each Eulerian derivative of the
reading of a profile costs `D^C λ^(3/2)`, and only `D^C` for a profile that does not depend on the
phase, which are (5.44) and (5.45). The bounds for the oscillation, the mean and the residual in
Lemma 5.8 follow from them. This module states the lemma for the hypotheses of Subsection 5.1,
with the inverse deformation of the parent supplied.

## The idea

By the chain rule, an Eulerian derivative of the reading of a profile is the reading of
`(D_aX)⁻ᵀ(∇_a + k ∂ₛ)` applied to the profile. In the norms that carry the factor `ℓ` on a label
derivative and `h` on a phase derivative, `∇_a` costs `ℓ⁻¹`, a power of `D`, and `k ∂ₛ` costs
`|k| h⁻¹ ≤ D λ^(3/2)`, since `|k| ≤ D λ` and `h = λ^(-1/2)`. The coefficient `(D_aX)⁻¹` and its
label derivatives cost powers of `D` that the radius `ℓ` absorbs. Iterating `m` times and
dividing by the weight gives the supremum bound with the factor `γ(t)`. The Hölder norm of order
`m` is bounded by the suprema of the derivatives up to the order `m + 1`. For a profile without
phase only `∇_a` occurs.

## Main results

* **family**
  `TorusEuler.HierarchyTwistedProfile.TruncatedHierarchyParent.exists_paperLemma57_graphReadout`:
  there are constants `L n ≥ 1` such that for every parent with the hypotheses of Subsection 5.1
  (numbers `D`, `λ`, with `|κ(t₀, 0)| = λ`), every `a ≥ 7`, `ℓ = D⁻ᵃ`, `h = λ^(-1/2)`, every profile
  `f`, every order `m`, every `τ ∈ [0, T]`, every continuous positive weight `γ` on `[τ, T]` and
  every `t ∈ [τ, T]`, the reading `F` of `f` at the time `t` satisfies
  `∑_{|β| = m} sup |∂ᵝF| ≤ 3ᵐ c_m γ(t) ‖f‖_[m],γ`, lies in `C^{m,1/2}`, and
  `‖F‖_{C^{m,1/2}} ≤ 3(m + 1) c_{m+1} γ(t) ‖f‖_[m+1],γ`, where `c_n` is a constant of the order
  times `(D^(max(a,1)+1) λ^(3/2))ⁿ`. If `f` does not depend on the phase, the same holds with
  `c_n` a constant times `D^((a+1)n)`.

## Relations

The theorem is `TorusEuler.HierarchyTwistedProfile.paperLemma57_graphWeighted` and
`TorusEuler.HierarchyTwistedProfile.paperLemma57_graphMeanWeighted`
(`Euler.Torus.Paper.GraphReadout`), which take the inverse deformation and its bounds as
hypotheses, applied with the bounds of
`TorusEuler.HierarchyTwistedProfile.TruncatedHierarchyParent.exists_physicalParentInputs`
(`Euler.Torus.Paper.PhysicalParentInputs`). The reading of a profile is
`TorusEuler.HierarchyTwistedProfile.graphRead` (`Euler.Torus.Hierarchy.PhysicalGraph`), the norm
is `TorusEuler.HierarchyTwistedProfile.amplitudeSeminorm`, and the Hölder class and norm are
`TorusEuler.SpatialHolderHalf` and `TorusEuler.spatialHolderHalfNorm`
(`Euler.Torus.Fourier.HolderTail`). No other module uses the theorem: the authors' ledger lists
it under Lemma 5.7, and the main theorems use the working estimates of
`Euler.Torus.Hierarchy.GraphNorms`.

## What stays open

The weight `γ` and the starting time `τ` are arbitrary; with `τ = 0` and `γ = 1` the statement is
the unweighted form of the lemma on `[0, T]`. The profiles are those of the library: smooth,
of period one in the phase and invariant under `(a, s) ↦ (a + n, s + k·n)`. This replaces the
paper's hypothesis that the profile does not depend on the phase outside the envelope and
extends periodically. The power of `D` per derivative is `max(a, 1) + 1`, where `a` is the
exponent of the radius; the paper writes an absolute exponent. The constants are functions of
`L` that are written out in `Euler.Torus.Paper.GraphReadout` and are not evaluated.
-/

@[expose] public section

open Set

namespace TorusEuler.HierarchyTwistedProfile.TruncatedHierarchyParent

open InductiveEulerStage

/-- The graph bounds apply to the actual inverse label flow of every physical
truncated parent. The parent coframe budget depends only on derivative order.
The unit weight gives the full-slab version.

Statement (Lemma 5.7). For every normed space `E` there are constants `L n ≥ 1` with the
following property. Let `data` be the hypotheses of Subsection 5.1 for a parent with the numbers
`D` and `freq`, let `t₀ ∈ [0, T]` with `|κ(t₀, 0)| = freq`, and let `a ≥ 7`, `ell = D⁻ᵃ`,
`h = freq^(-1/2)`. Let `f` be a profile with values in `E`, `m` an order, `0 ≤ τ ≤ T`, `γ`
continuous and positive on `[τ, T]`, and `t ∈ [τ, T]`. Write `F` for the reading of `f` at the
time `t`, the function `x ↦ f(t, a, k·a)` with `a = X⁻¹(t, x)`, and `N n` for the weighted norm
`‖f‖_[n],γ` on `[τ, T]`. Then, with
`c n = oscillatoryGraphJetCost (L (m+1)) n · D^((max a 1 + 1) n) · freq^(3n/2)`:
the sum over the `3ᵐ` ordered words of length `m` of the suprema of the corresponding partial
derivatives of `F` is at most `3ᵐ c m · γ(t) · N m`, which is (5.44); `F` is of class `C^{m,1/2}`;
and its Hölder norm of order `m` is at most `3(m+1) · c (m+1) · γ(t) · N (m+1)`, which is (5.45).
If `f` does not depend on the phase, the same three assertions hold with
`c n = meanGraphJetCost (L (m+1)) n · D^((a+1) n)`, without a power of `freq`.

Use. These are the two estimates that turn the bounds of Theorem 5.6 into the Eulerian bounds
of Lemma 5.8.

Proof. The hypotheses of Subsection 5.1 give the bounds for the inverse deformation and its
label derivatives and `|k| ≤ D · freq`; the two general forms of the lemma then apply. -/
theorem exists_paperLemma57_graphReadout {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∃ L : ℕ → ℝ, (∀ n, 1 ≤ L n) ∧
      ∀ {U : Velocity} {X : ℝ → Velocity} {p : Pressure} {T D freq t₀ t : ℝ}
        {k : Vec3} {hT : 0 < T} {d : ParentGeometry hT U X k},
        TruncatedHierarchyParent d p D freq → t₀ ∈ Icc 0 T →
        ‖labelWaveVector X 0 0 k t₀‖ = freq →
        ∀ (a : ℕ), 7 ≤ a → ∀ (m : ℕ) (f : HierarchyTwistedProfile T k E)
          {τ : ℝ} (hτ : 0 ≤ τ) (hτT : τ ≤ T), t ∈ Icc τ T → ∀ (γ : ℝ → ℝ)
          (hγ : ContinuousOn γ (Icc τ T)) (hpos : ∀ s ∈ Icc τ T, 0 < γ s),
        let ell := (D ^ a)⁻¹
        let h := freq ^ (-1 / 2 : ℝ)
        let F := graphRead (fun s => X s 0) f t
        let N (n : ℕ) := amplitudeSeminorm False ell h n hT hτ hτT γ hγ hpos f
        let bound (factor : ℕ → ℝ) :=
          (∑ i : Fin m → Fin 3, spatialSupNorm (spatialDerivativeWord (List.ofFn i) F)) ≤
            (3 : ℝ) ^ m * factor m * γ t * N m ∧
          SpatialHolderHalf m F ∧
          spatialHolderHalfNorm m F ≤ (3 * (m + 1) : ℝ) * factor (m + 1) * γ t * N (m + 1)
        bound (fun n => oscillatoryGraphJetCost (L (m + 1)) n * D ^ ((max a 1 + 1) * n) *
          freq ^ ((3 : ℝ) * n / 2)) ∧
        (HierarchyPeriodicProfile.PhaseIndependent f.val.val →
          bound (fun n => meanGraphJetCost (L (m + 1)) n * D ^ ((a + 1) * n))) := by
  obtain ⟨R, C, e, _, hC, hInputs⟩ := exists_physicalParentInputs
  refine ⟨stageCoframeOrderConstant C, stageCoframeOrderConstant_ge_one C hC, ?_⟩
  intro U X p T D freq t₀ t k hT d data ht₀ hCarrier a ha m f τ hτ hτT ht γ hγ hpos
    ell h F N bound
  have inputs : PhysicalParentInputs d D freq a e R C := hInputs data ht₀ hCarrier a ha
  have hD : 1 ≤ D := one_le_two.trans data.scale_ge_two
  have hf := data.frequency_ge_one
  have hh : 0 < h := Real.rpow_pos_of_pos (zero_lt_one.trans_le hf) _
  have htFull : t ∈ Icc 0 T := ⟨hτ.trans ht.1, ht.2⟩
  have hL := stageCoframeOrderConstant_ge_one C hC (m + 1)
  refine ⟨paperLemma57_graphWeighted hT f hτ hτT γ hγ hpos ht inputs.radius_pos hh
    hD hf hL inputs.radius_inverse.le rfl inputs.carrier (inputs.inverse_smooth t htFull)
    (inputs.coframe_readout t htFull) (inputs.coframe_smooth t htFull)
    (inputs.scaled_coframe (m + 1) t htFull), fun hmean => ?_⟩
  exact paperLemma57_graphMeanWeighted hT f hmean hτ hτT γ hγ hpos ht inputs.radius_pos
    hD hL inputs.radius_inverse.le (inputs.inverse_smooth t htFull)
    (inputs.coframe_readout t htFull) (inputs.coframe_smooth t htFull)
    (inputs.scaled_coframe (m + 1) t htFull)

end TorusEuler.HierarchyTwistedProfile.TruncatedHierarchyParent
