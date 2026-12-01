/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Weak.StatementsTime
public import NavierStokes.Unforced.Weak.AdvectionByParts
public import NavierStokes.Unforced.FreqTr.PairingByParts
import PDE.Analysis.Integration.CompactPairing
public import PDE.Analysis.Complex.Definitions

/-!
# The space integral of the weak profile equations at one time

Tested with a scaled test field, the weak profile equations have an integrand in time and space, and
we compute its integral in space at a fixed time `σ`. Given `PairingVelocity` and
`AdvectionByParts`, `Breakdown.WeakProfile.sliceIntegrand_holds` shows that for a slice `(f, g)`
represented by `w` in `X` this integral is `similarityRate (fun _ => w) α s₀ φ σ`. Represented means
that the velocity of `w` is `f` and its partial derivatives are the columns of `g` almost
everywhere. `Breakdown.WeakProfile.similarityIdentity_holds` takes the proposition as a hypothesis,
and `NavierStokes.Unforced.Weak.Main` supplies the proof.

## Motivation

Tested with a scaled test field, the weak profile equations have an integrand in time and
space. This module computes its integral in space at a fixed time, in terms of the element of
the Hilbert space that represents the slice. It serves the step from a weak profile to an
orbit, for the breakdown on `ℝ³` from a weak profile (question `unforced`).

## The idea

The test field is `α(σ) λ² (-Δφ)(λ y)` with `λ = e^{-(σ-s₀)/2}`. Its time derivative produces a
term with `α'`, a term with `α` and a term with `y · ∇`. The last two cancel against the terms
`-W · φ` and `-½ W · (y · ∇)φ` of the weak equations. What remains at the point `y` is
`-α' f · N + α ∑ᵢ g eᵢ · ∂ᵢN - α ∑ᵢ fᵢ (f · ∂ᵢN)` with `N = -Δ(φ(λ ·))`. Integration in `y` turns
the first term into the inner product with the embedding of `φ(λ ·)`, the second into the
inner product with the embedding of `N`, and the third into the trilinear form, by integration
by parts in the advection term.

## Main results

* **all** `Breakdown.WeakProfile.sliceIntegrand_holds`: given the propositions `PairingVelocity`
  and `AdvectionByParts`, let `w` in `X` have velocity `f` and partial derivatives the columns
  of `g` almost everywhere, for a slice `(f, g)`. Then for all smooth `α` with compact support,
  all `s₀`, `σ` and all test fields `φ`, the integral in `y` of the integrand of the weak profile
  equations for the constant family `(f, g)` and the scaled test field equals the similarity
  rate of the constant curve `w` at `σ`. This is the proposition `SliceIntegrand`.
* **general lemma** `Breakdown.WeakProfile.Internal.SliceIntegrand.pointwise`: the formula for the
  integrand at a point stated above.
* **general lemma** `Breakdown.WeakProfile.Internal.SliceIntegrand.deriv_scaledTest`: the time
  derivative of the scaled test field.
* **general lemma** `Breakdown.WeakProfile.Internal.SliceIntegrand.partial_pairing`: given
  `PairingVelocity`, for `x` in `X` and a test field `M`,
  `∫ ∑ᵢ ∂ᵢx · ∂ᵢM dy = ⟨x, embed M⟩`.
* And 7 further lemmas on derivatives of scaled fields and on integrability.

## Relations

Uses the propositions of `NavierStokes.Unforced.Weak.StatementsTime`, the form of
`NavierStokes.Unforced.Weak.AdvectionByParts` and `NavierStokes.Unforced.FreqTr.PairingByParts`.
Used by `NavierStokes.Unforced.Weak.Main` and `NavierStokes.Unforced.CertTorus.TopStatements`.

## What stays open

`PairingVelocity` and `AdvectionByParts` are hypotheses of the statement; the modules of the
same names in this folder prove them.
-/

@[expose] public section

open MeasureTheory Set Real
open scoped ENNReal ContDiff

noncomputable section

namespace Breakdown.WeakProfile

open Freq

namespace Internal.SliceIntegrand

theorem spaceScale_eq (b : ℝ) (φ : Space → Space) :
    spaceScale b φ = fun z => (1 : ℝ) • φ (b • z) := by
  funext z
  simp [spaceScale]

theorem partial_scaled {N : Space → Space} (hN : Differentiable ℝ N) (c b : ℝ) (j : Fin 3) :
    partialField (fun z => c • N (b • z)) j = fun x => (c * b) • partialField N j (b • x) :=
  funext fun x => fderiv_scaled hN c b x (unitVector j)

theorem negSsp_scaled {N : Space → Space} (hN : ContDiff ℝ ∞ N) (c b : ℝ) :
    negSsp (fun z => c • N (b • z)) = fun x => (c * b * b) • negSsp N (b • x) := by
  have hd : ∀ {g : Space → Space}, ContDiff ℝ ∞ g → Differentiable ℝ g :=
    fun hg => hg.differentiable (by simp)
  have hs : ContDiff ℝ ∞ (fun z => c • N (b • z)) :=
    (hN.comp (contDiff_id.const_smul b)).const_smul c
  have key : ∀ j, partialField (partialField (fun z => c • N (b • z)) j) j =
      fun x => (c * b * b) • partialField (partialField N j) j (b • x) := by
    intro j
    rw [partial_scaled (hd hN), partial_scaled (hd (Freq.smooth_partial hN j))]
  rw [Freq.negSsp_eq hs, Freq.negSsp_eq hN]
  funext x
  simp only [key, Finset.smul_sum, smul_neg]

theorem hasDerivAt_scale (s₀ σ : ℝ) :
    HasDerivAt (similarityScale s₀) (similarityScale s₀ σ * (-1 / 2)) σ := by
  unfold similarityScale
  exact (((hasDerivAt_id' σ).sub_const s₀).neg.div_const 2).exp

/-- The time derivative of the scaled test field `scaledTest α s₀ φ` at a point `y`, for
differentiable `α` and `negSsp φ`. With `b = similarityScale s₀ σ`, the derivative at `σ` is `(α σ *
b ^ 2) • fderiv ℝ (negSsp φ) (b • y) ((b * (-1 / 2)) • y) + (deriv α σ * b ^ 2 - α σ * b ^ 2) •
negSsp φ (b • y)`. -/
theorem deriv_scaledTest {α : ℝ → ℝ} (hα : Differentiable ℝ α) {φ : Space → Space}
    (hN : Differentiable ℝ (negSsp φ)) (s₀ σ : ℝ) (y : Space) :
    deriv (fun t => scaledTest α s₀ φ t y) σ =
      (α σ * similarityScale s₀ σ ^ 2) •
          fderiv ℝ (negSsp φ) (similarityScale s₀ σ • y) ((similarityScale s₀ σ * (-1 / 2)) • y) +
        (deriv α σ * similarityScale s₀ σ ^ 2 - α σ * similarityScale s₀ σ ^ 2) •
          negSsp φ (similarityScale s₀ σ • y) := by
  have hb := hasDerivAt_scale s₀ σ
  have hc := (hα σ).hasDerivAt.mul (hb.pow 2)
  have hcurve : HasDerivAt (fun t => negSsp φ (similarityScale s₀ t • y))
      (fderiv ℝ (negSsp φ) (similarityScale s₀ σ • y) ((similarityScale s₀ σ * (-1 / 2)) • y)) σ :=
    HasFDerivAt.comp_hasDerivAt (l := negSsp φ) (f := fun t => similarityScale s₀ t • y) σ
      (hN (similarityScale s₀ σ • y)).hasFDerivAt (hb.smul_const y)
  have h := hc.smul hcurve
  unfold scaledTest
  refine h.deriv.trans ?_
  congr 1
  congr 1
  norm_num
  ring

/-- The integrand of the weak profile equations at a point `(σ, y)`, for the constant family
`(f, g)` and the scaled test field `scaledTest α s₀ φ`. For differentiable `α` and a test field `φ`
it equals `-deriv α σ * ⟨f y, N y⟩ + α σ * ∑ᵢ ⟨g y eᵢ, ∂ᵢN y⟩ - α σ * ∑ᵢ f y i * ⟨f y, ∂ᵢN y⟩`. Here
`N = negSsp (spaceScale (similarityScale s₀ σ) φ)`, `eᵢ = unitVector i` and
`∂ᵢN y = fderiv ℝ N y eᵢ`. -/
theorem pointwise {α : ℝ → ℝ} (hα : Differentiable ℝ α) {φ : Space → Space} (hφ : IsTestField φ)
    (s₀ σ : ℝ) (f : Space → Space) (g : Space → (Space →L[ℝ] Space)) (y : Space) :
    weakSimilarityIntegrand (fun _ => f) (fun _ => g) (scaledTest α s₀ φ) (σ, y) =
      -deriv α σ * inner ℝ (f y) (negSsp (spaceScale (similarityScale s₀ σ) φ) y) +
        α σ * ∑ i : Fin 3, inner ℝ (g y (unitVector i))
          (fderiv ℝ (negSsp (spaceScale (similarityScale s₀ σ) φ)) y (unitVector i)) -
        α σ * ∑ i : Fin 3, f y i * inner ℝ (f y)
          (fderiv ℝ (negSsp (spaceScale (similarityScale s₀ σ) φ)) y (unitVector i)) := by
  have hNs := (Freq.negSsp_isTestField hφ).1
  have hNd : Differentiable ℝ (negSsp φ) := hNs.differentiable (by simp)
  have e3 : negSsp (spaceScale (similarityScale s₀ σ) φ) = fun x =>
      (1 * similarityScale s₀ σ * similarityScale s₀ σ) • negSsp φ (similarityScale s₀ σ • x) := by
    rw [spaceScale_eq]
    exact negSsp_scaled hφ.1 1 _
  have e4 : ∀ v, fderiv ℝ (negSsp (spaceScale (similarityScale s₀ σ) φ)) y v =
      (1 * similarityScale s₀ σ * similarityScale s₀ σ * similarityScale s₀ σ) •
        fderiv ℝ (negSsp φ) (similarityScale s₀ σ • y) v := by
    intro v
    rw [e3]
    exact fderiv_scaled hNd _ _ y v
  have e2 : ∀ v, fderiv ℝ (scaledTest α s₀ φ σ) y v =
      (α σ * similarityScale s₀ σ ^ 2 * similarityScale s₀ σ) •
        fderiv ℝ (negSsp φ) (similarityScale s₀ σ • y) v :=
    fun v => fderiv_scaled hNd _ _ y v
  have e1 := deriv_scaledTest hα hNd s₀ σ y
  have e5 : scaledTest α s₀ φ σ y =
      (α σ * similarityScale s₀ σ ^ 2) • negSsp φ (similarityScale s₀ σ • y) := rfl
  unfold weakSimilarityIntegrand
  simp only [e1, e2, e4, e5]
  rw [e3]
  simp only [map_smul, inner_add_right, inner_smul_right, Fin.sum_univ_three]
  ring

/-- If `PairingVelocity` holds, then for `x` in `X` and a test field `M`,
`∫ ∑ᵢ ⟨partialX i x y, ∂ᵢM y⟩ dy = ⟨x, embedX M⟩`. -/
theorem partial_pairing (hPV : PairingVelocity) (x : X) {M : Space → Space} (hM : IsTestField M) :
    ∫ y, ∑ i : Fin 3, inner ℝ ((partialX i x : Space → Space) y) (fderiv ℝ M y (unitVector i)) =
      inner ℝ x (embedX M) := by
  have hd : ∀ i : Fin 3, Continuous (fun y => fderiv ℝ M y (unitVector i)) := fun i =>
    (hM.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hc : ∀ i : Fin 3, HasCompactSupport (fun y => fderiv ℝ M y (unitVector i)) := fun i =>
    hM.2.1.fderiv_apply (𝕜 := ℝ) (unitVector i)
  have hm : ∀ i : Fin 3, MemLp (fun y => fderiv ℝ M y (unitVector i)) 2 volume := fun i =>
    (hd i).memLp_of_hasCompactSupport (hc i)
  have hint : ∀ (z : X) (i : Fin 3), Integrable (fun y =>
      inner ℝ ((partialX i z : Space → Space) y) (fderiv ℝ M y (unitVector i))) volume :=
    fun z i => MeasureTheory.LocallyIntegrable.integrable_inner_right_of_hasCompactSupport ((Lp.memLp (partialX i z)).locallyIntegrable (by norm_num))
      (hd i) (hc i)
  have hL2 : ∀ (z : X) (i : Fin 3), ∫ y, inner ℝ ((partialX i z : Space → Space) y)
      (fderiv ℝ M y (unitVector i)) = inner ℝ (partialX i z) ((hm i).toLp _) := by
    intro z i
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(hm i).coeFn_toLp] with y hy
    rw [hy]
  have hsplit : ∀ z : X, ∫ y, ∑ i : Fin 3, inner ℝ ((partialX i z : Space → Space) y)
      (fderiv ℝ M y (unitVector i)) = ∑ i : Fin 3, inner ℝ (partialX i z) ((hm i).toLp _) := by
    intro z
    rw [integral_finsetSum _ (fun i _ => hint z i)]
    exact Finset.sum_congr rfl fun i _ => hL2 z i
  rw [hsplit]
  have hcont : Continuous (fun z : X => ∑ i : Fin 3, inner ℝ (partialX i z) ((hm i).toLp _)) :=
    continuous_finsetSum _ fun i _ => ((partialX i).continuous.inner continuous_const)
  have heq : (fun z : X => ∑ i : Fin 3, inner ℝ (partialX i z) ((hm i).toLp _)) =
      fun z => inner ℝ z (embedX M) := by
    apply Continuous.ext_on testDense_holds.2 hcont (continuous_id.inner continuous_const)
    intro z hz
    obtain ⟨ψ, hψ, rfl⟩ := testSpan_holds z hz
    have hdψ := isDecayField_of_isTestField hψ
    show ∑ i : Fin 3, inner ℝ (partialX i (embedX ψ)) ((hm i).toLp _) =
      inner ℝ (embedX ψ) (embedX M)
    rw [← hsplit, hPV _ M hM]
    have hall : ∀ᵐ y ∂volume, ∀ i : Fin 3,
        (partialX i (embedX ψ) : Space → Space) y = partialField ψ i y :=
      ae_all_iff.2 fun i => partial_holds.1 ψ hdψ i
    have e1 : (fun y => ∑ i : Fin 3, inner ℝ ((partialX i (embedX ψ) : Space → Space) y)
        (fderiv ℝ M y (unitVector i))) =ᵐ[volume]
        fun y => ∑ i : Fin 3, inner ℝ (fderiv ℝ ψ y (unitVector i)) (fderiv ℝ M y (unitVector i)) := by
      filter_upwards [hall] with y hy
      simp only [hy, partialField]
    have e2 : (fun y => inner ℝ ((velocity (embedX ψ) : Space → Space) y) (negSsp M y))
        =ᵐ[volume] fun y => inner ℝ (ψ y) (negSsp M y) := by
      filter_upwards [velocityDecay_holds ψ hdψ] with y hy
      rw [hy]
    rw [integral_congr_ae e1, integral_congr_ae e2]
    exact pairingByParts ψ M hdψ hM
  exact congrFun heq x

end Internal.SliceIntegrand

open Internal.SliceIntegrand in
/-- If `PairingVelocity` and `AdvectionByParts` hold, the space integral of the integrand of the
weak profile equations for a slice is a similarity rate. Let `w` in `X` have velocity `f` and
partial derivatives the columns of `g` almost everywhere, for a slice `(f, g)`. Then for all smooth
`α` with compact support, all `s₀`, `σ` and all test fields `φ`, the integral in `y` of the
integrand for the constant family `(f, g)` and the scaled test field equals the similarity rate of
the constant curve `w` at `σ` (the proposition `SliceIntegrand`). -/
theorem sliceIntegrand_holds : SliceIntegrand := by
  intro hPV hAd w f g C _hS hv hg α s₀ σ φ hα _hαc hφ
  have hαd : Differentiable ℝ α := hα.differentiable (by simp)
  have hβ : similarityScale s₀ σ ≠ 0 := (Real.exp_pos _).ne'
  have hχ := isTestField_scale hφ hβ
  have hM := Freq.negSsp_isTestField hχ
  obtain ⟨K, hK⟩ := Internal.AdvectionByParts.pairForm_bound hM
  have hall : ∀ᵐ y ∂volume, f y = (velocity w : Space → Space) y ∧
      ∀ i : Fin 3, g y (unitVector i) = (partialX i w : Space → Space) y := by
    filter_upwards [hv, ae_all_iff.2 hg] with y h1 h2
    exact ⟨h1.symm, fun i => (h2 i).symm⟩
  have hae : (fun y => weakSimilarityIntegrand (fun _ => f) (fun _ => g) (scaledTest α s₀ φ) (σ, y))
      =ᵐ[volume] fun y =>
        -deriv α σ * inner ℝ ((velocity w : Space → Space) y)
            (negSsp (spaceScale (similarityScale s₀ σ) φ) y) +
          α σ * ∑ i : Fin 3, inner ℝ ((partialX i w : Space → Space) y)
            (fderiv ℝ (negSsp (spaceScale (similarityScale s₀ σ) φ)) y (unitVector i)) -
          α σ * Internal.AdvectionByParts.pairForm (negSsp (spaceScale (similarityScale s₀ σ) φ))
            (velocity w) (velocity w) y := by
    filter_upwards [hall] with y hy
    rw [pointwise hαd hφ s₀ σ f g y, hy.1]
    simp only [hy.2, Internal.AdvectionByParts.pairForm]
  rw [integral_congr_ae hae]
  have i1 : Integrable (fun y => inner ℝ ((velocity w : Space → Space) y)
      (negSsp (spaceScale (similarityScale s₀ σ) φ) y)) volume :=
    MeasureTheory.LocallyIntegrable.integrable_inner_right_of_hasCompactSupport ((Lp.memLp (velocity w)).locallyIntegrable (by norm_num))
      hM.1.continuous hM.2.1
  have i2 : Integrable (fun y => ∑ i : Fin 3, inner ℝ ((partialX i w : Space → Space) y)
      (fderiv ℝ (negSsp (spaceScale (similarityScale s₀ σ) φ)) y (unitVector i))) volume :=
    integrable_finsetSum _ fun i _ => MeasureTheory.LocallyIntegrable.integrable_inner_right_of_hasCompactSupport
      ((Lp.memLp (partialX i w)).locallyIntegrable (by norm_num))
      ((hM.1.continuous_fderiv (by simp)).clm_apply continuous_const)
      (hM.2.1.fderiv_apply (𝕜 := ℝ) _)
  have i3 := (hK (velocity w) (velocity w)).1
  have h5 : ∫ y, Internal.AdvectionByParts.pairForm (negSsp (spaceScale (similarityScale s₀ σ) φ))
      (velocity w) (velocity w) y = -trilinear w w (negSsp (spaceScale (similarityScale s₀ σ) φ)) :=
    hAd w _ hM
  have j1 : Integrable (fun y => -deriv α σ * inner ℝ ((velocity w : Space → Space) y)
      (negSsp (spaceScale (similarityScale s₀ σ) φ) y)) volume := i1.const_mul _
  have j2 : Integrable (fun y => α σ * ∑ i : Fin 3, inner ℝ ((partialX i w : Space → Space) y)
      (fderiv ℝ (negSsp (spaceScale (similarityScale s₀ σ) φ)) y (unitVector i))) volume :=
    i2.const_mul _
  have j3 : Integrable (fun y => α σ * Internal.AdvectionByParts.pairForm
      (negSsp (spaceScale (similarityScale s₀ σ) φ)) (velocity w) (velocity w) y) volume :=
    i3.const_mul _
  have j12 : Integrable (fun y => -deriv α σ * inner ℝ ((velocity w : Space → Space) y)
      (negSsp (spaceScale (similarityScale s₀ σ) φ) y) +
        α σ * ∑ i : Fin 3, inner ℝ ((partialX i w : Space → Space) y)
          (fderiv ℝ (negSsp (spaceScale (similarityScale s₀ σ) φ)) y (unitVector i))) volume :=
    j1.add j2
  rw [integral_sub j12 j3, integral_add j1 j2, integral_const_mul, integral_const_mul,
    integral_const_mul, ← hPV w _ hχ, partial_pairing hPV w hM, h5]
  unfold similarityRate weakRate
  ring

end Breakdown.WeakProfile
