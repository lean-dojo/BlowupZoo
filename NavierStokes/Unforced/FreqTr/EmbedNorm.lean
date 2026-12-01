/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FreqTr.Statements
import PDE.Analysis.MeasureTheory.LpNorm
public import PDE.Analysis.Complex.Definitions

/-!
# The embedding of fields is linear and its norm is the `L²` norm of the gradient

The space `X` measures a decay field `f` by its gradient, `‖embedX f‖² = ∫ ∑ᵢ ‖∂ᵢf‖²`, and `embedX`
respects sums, differences and real multiples of decay fields. The main result is
`Breakdown.Freq.embedNormLinear`: if `FieldOpRealized`, `GradCompatible` and `EmbedMem` hold, then
`EmbedNorm` and `EmbedLinear` hold. `Breakdown.Freq.embedNormLinear_holds` in
`NavierStokes.Unforced.FreqTr.Realization` applies it to the proofs of the three hypotheses.

## Motivation

Which norm does the space `X` put on a velocity field? The notion of a realization asks for
`‖embed f‖² = ∫ |∇f|²` and for additivity of the embedding on decay fields (fields `embed_norm`
and `embed_sub` of `Breakdown.Realization`). The module serves the realization of the equations
on the Fourier side (step 1 of the chain; question `unforced`). Every headline chain reaches
it.

## The idea

The symbol is `ofGrad f (ξ) = ∑ₖ (-i ξₖ/|ξ|) Gₖ(ξ)` with `Gₖ = F(∂ₖf)`. The compatibility
`ξₖ Gⱼ = ξⱼ Gₖ` (statement `GradCompatible`) gives, at every `ξ ≠ 0`,
`|ofGrad f (ξ)|² = ∑ₖ |Gₖ(ξ)|²`. The Fourier transform is an isometry of `L²`, so the integral
of the right side is `∑ₖ ∫ |∂ₖf|²`. Linearity holds because partial derivatives are linear, the
partial derivatives of decay fields are in `L²`, and the symbol of a decay field lies in `Sig`
(statement `EmbedMem`), so that the embedding is given by `ofGrad`.

## Main results

* **all** `Breakdown.Freq.embedNormLinear`: if `FieldOpRealized`, `GradCompatible` and
  `EmbedMem` hold, then for every decay field `f`, `‖embedX f‖² = ∫ ∑ᵢ ‖∂ᵢf‖²` (`EmbedNorm`),
  and `embedX` is additive, subtractive and homogeneous on decay fields (`EmbedLinear`).

The other 23 declarations are private.

## Relations

`NavierStokes.Unforced.FreqTr.GradCompat` and `NavierStokes.Unforced.FreqTr.EmbedMem` prove the
hypotheses. `NavierStokes.Unforced.FreqTr.Realization` closes the theorem as
`Breakdown.Freq.embedNormLinear_holds` and uses it for the fields `embed_norm` and `embed_sub`
of `Breakdown.Freq.realization` and in most later statements.

## What stays open

Nothing inside the folder: `NavierStokes.Unforced.FreqTr.Realization` proves the hypotheses. The
identities are for decay fields; outside this class `embedX` may be zero by definition.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set Real
open scoped ENNReal ContDiff

noncomputable section

namespace Breakdown.Freq

namespace Internal.EmbedNorm

private theorem partialField_add {f g : Space → Space} (hf : IsDecayField f) (hg : IsDecayField g)
    (k : Fin 3) : partialField (f + g) k = partialField f k + partialField g k := by
  funext x
  simp only [partialField, Pi.add_apply]
  rw [fderiv_add (hf.1.differentiable (by simp) x) (hg.1.differentiable (by simp) x)]
  rfl

private theorem partialField_sub {f g : Space → Space} (hf : IsDecayField f) (hg : IsDecayField g)
    (k : Fin 3) : partialField (f - g) k = partialField f k - partialField g k := by
  funext x
  simp only [partialField, Pi.sub_apply]
  rw [fderiv_sub (hf.1.differentiable (by simp) x) (hg.1.differentiable (by simp) x)]
  rfl

private theorem partialField_smul (c : ℝ) (f : Space → Space) (k : Fin 3) :
    partialField (c • f) k = c • partialField f k := by
  funext x
  simp only [partialField, Pi.smul_apply, fderiv_const_smul_field]
  rfl

private theorem ofGrad_add {f g : Space → Space} (hf : IsDecayField f) (hg : IsDecayField g) :
    ofGrad (f + g) = ofGrad f + ofGrad g := by
  have h : ∀ k, toLpOrZero 2 (partialField (f + g) k) =
      toLpOrZero 2 (partialField f k) + toLpOrZero 2 (partialField g k) := by
    intro k
    rw [partialField_add hf hg, toLpOrZero_eq ((memLp_partialField hf k).add (memLp_partialField hg k)),
      toLpOrZero_eq (memLp_partialField hf k), toLpOrZero_eq (memLp_partialField hg k)]
    exact MemLp.toLp_add _ _
  simp only [ofGrad, h, map_add, Finset.sum_add_distrib]

private theorem ofGrad_sub {f g : Space → Space} (hf : IsDecayField f) (hg : IsDecayField g) :
    ofGrad (f - g) = ofGrad f - ofGrad g := by
  have h : ∀ k, toLpOrZero 2 (partialField (f - g) k) =
      toLpOrZero 2 (partialField f k) - toLpOrZero 2 (partialField g k) := by
    intro k
    rw [partialField_sub hf hg, toLpOrZero_eq ((memLp_partialField hf k).sub (memLp_partialField hg k)),
      toLpOrZero_eq (memLp_partialField hf k), toLpOrZero_eq (memLp_partialField hg k)]
    exact MemLp.toLp_sub _ _
  simp only [ofGrad, h, map_sub, Finset.sum_sub_distrib]

private theorem ofGrad_smul (c : ℝ) {f : Space → Space} (hf : IsDecayField f) :
    ofGrad (c • f) = c • ofGrad f := by
  have h : ∀ k, toLpOrZero 2 (partialField (c • f) k) = c • toLpOrZero 2 (partialField f k) := by
    intro k
    rw [partialField_smul, toLpOrZero_eq ((memLp_partialField hf k).const_smul c),
      toLpOrZero_eq (memLp_partialField hf k)]
    exact MemLp.toLp_const_smul _ _
  simp only [ofGrad, h, map_smul, Finset.smul_sum]

private theorem embedX_coe {f : Space → Space} (h : ofGrad f ∈ Sig) : (embedX f : L2C) = ofGrad f := by
  unfold embedX
  rw [dite_eq_left h]

private theorem embedLinear_of (h3 : EmbedMem) : EmbedLinear := by
  refine ⟨fun f g hf hg => ?_, fun f g hf hg => ?_, fun c f hf => ?_⟩
  · apply Subtype.ext
    rw [Submodule.coe_add, embedX_coe (h3 f hf), embedX_coe (h3 g hg),
      embedX_coe (by rw [ofGrad_add hf hg]; exact add_mem (h3 f hf) (h3 g hg)), ofGrad_add hf hg]
  · apply Subtype.ext
    rw [Submodule.coe_sub, embedX_coe (h3 f hf), embedX_coe (h3 g hg),
      embedX_coe (by rw [ofGrad_sub hf hg]; exact sub_mem (h3 f hf) (h3 g hg)), ofGrad_sub hf hg]
  · apply Subtype.ext
    rw [Submodule.coe_smul, embedX_coe (h3 f hf),
      embedX_coe (by rw [ofGrad_smul c hf]; exact Submodule.smul_mem _ c (h3 f hf)), ofGrad_smul c hf]

private theorem norm_sq_sum_gradSymbol {ξ : Space} (hξ : ξ ≠ 0) (a : Fin 3 → Coef)
    (hc : ∀ j k : Fin 3, (ξ k : ℝ) • a j = (ξ j : ℝ) • a k) :
    ‖∑ k, gradSymbol k ξ • a k‖ ^ 2 = ∑ k, ‖a k‖ ^ 2 := by
  set w : Coef := ∑ i, (ξ i : ℝ) • a i with hw
  have hr : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
  have hsq : ‖ξ‖ ^ 2 = ∑ i, (ξ i) ^ 2 := EuclideanSpace.real_norm_sq_eq ξ
  have h1 : ∑ k, gradSymbol k ξ • a k = (-(Complex.I / (‖ξ‖ : ℂ))) • w := by
    rw [hw, Finset.smul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [← Complex.coe_smul, smul_smul]
    congr 1
    simp only [gradSymbol]
    ring
  have h2 : ∀ k, (‖ξ‖ ^ 2) • a k = (ξ k : ℝ) • w := by
    intro k
    rw [hsq, Finset.sum_smul, hw, Finset.smul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [sq, mul_smul, ← hc i k, smul_comm]
  have h3 : ‖ξ‖ ^ 2 * ‖w‖ ^ 2 = ‖ξ‖ ^ 2 * (‖ξ‖ ^ 2 * ∑ k, ‖a k‖ ^ 2) := by
    have e : ∀ k, ‖(‖ξ‖ ^ 2) • a k‖ ^ 2 = ‖(ξ k : ℝ) • w‖ ^ 2 := fun k => by rw [h2 k]
    simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, abs_pow, abs_norm] at e
    calc ‖ξ‖ ^ 2 * ‖w‖ ^ 2 = ∑ k, (ξ k) ^ 2 * ‖w‖ ^ 2 := by rw [hsq, Finset.sum_mul]
      _ = ∑ k, (‖ξ‖ ^ 2) ^ 2 * ‖a k‖ ^ 2 := Finset.sum_congr rfl fun k _ => (e k).symm
      _ = _ := by rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
  have hp : 0 < ‖ξ‖ ^ 2 := by positivity
  have h4 : ‖w‖ ^ 2 = ‖ξ‖ ^ 2 * ∑ k, ‖a k‖ ^ 2 := mul_left_cancel₀ hp.ne' h3
  have h5 : ‖-(Complex.I / (‖ξ‖ : ℂ))‖ = ‖ξ‖⁻¹ := by simp
  rw [h1, norm_smul, mul_pow, h5, h4]
  field_simp

private theorem norm_complexify_sq (v : L2R) : ‖complexify v‖ ^ 2 = ‖v‖ ^ 2 := by
  rw [MeasureTheory.Lp.norm_sq_eq_integral_norm_sq, MeasureTheory.Lp.norm_sq_eq_integral_norm_sq]
  refine integral_congr_ae ?_
  filter_upwards [ContinuousLinearMap.coeFn_compLpL (p := 2) (μ := volume) complexifyVec v] with ξ hξ
  have e : (complexify v : Space → Coef) ξ = complexifyVec ((v : Space → Space) ξ) := hξ
  rw [e]
  simp [complexifyVec, EuclideanSpace.norm_sq_eq]

private theorem norm_gradHat_sq {f : Space → Space} (hf : IsDecayField f) (k : Fin 3) :
    ‖gradHat f k‖ ^ 2 = ∫ y, ‖fderiv ℝ f y (unitVector k)‖ ^ 2 := by
  have e1 : ‖gradHat f k‖ = ‖complexify (toLpOrZero 2 (partialField f k))‖ :=
    LinearIsometryEquiv.norm_map freqTrL2 _
  rw [e1, norm_complexify_sq, toLpOrZero_eq (memLp_partialField hf k), MeasureTheory.Lp.norm_sq_eq_integral_norm_sq]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_partialField hf k).coeFn_toLp] with y hy
  rw [hy]
  rfl

private theorem embedNorm_of (h1 : FieldOpRealized) (h2 : GradCompatible) (h3 : EmbedMem) : EmbedNorm := by
  intro f hf
  have en : ‖embedX f‖ = ‖ofGrad f‖ := by
    rw [← embedX_coe (h3 f hf)]
    rfl
  rw [en, MeasureTheory.Lp.norm_sq_eq_integral_norm_sq]
  have hae : ∀ᵐ ξ ∂volume, ‖(ofGrad f : Space → Coef) ξ‖ ^ 2 =
      ∑ k, ‖(gradHat f k : Space → Coef) ξ‖ ^ 2 := by
    have hc : ∀ᵐ ξ ∂volume, ∀ j k : Fin 3,
        (ξ k : ℝ) • (gradHat f j : Space → Coef) ξ = (ξ j : ℝ) • (gradHat f k : Space → Coef) ξ := by
      rw [Filter.eventually_all]
      intro j
      rw [Filter.eventually_all]
      intro k
      exact h2 f hf j k
    filter_upwards [ofGrad_ae h1 f, hc, Measure.ae_ne volume (0 : Space)] with ξ he hc' hne
    rw [he]
    exact norm_sq_sum_gradSymbol hne _ hc'
  rw [integral_congr_ae hae, integral_finsetSum _ (fun k _ =>
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).1 (Lp.memLp (gradHat f k))),
    integral_finsetSum (f := fun k y => ‖fderiv ℝ f y (unitVector k)‖ ^ 2) _ (fun k _ =>
      (memLp_two_iff_integrable_sq_norm (memLp_partialField hf k).aestronglyMeasurable).1 (memLp_partialField hf k))]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [← MeasureTheory.Lp.norm_sq_eq_integral_norm_sq, norm_gradHat_sq hf k]

end Internal.EmbedNorm

/-- On decay fields `embedX` is linear and `‖embedX f‖² = ∫ ∑ᵢ ‖∂ᵢf‖²`. These are `EmbedNorm` and
`EmbedLinear`, from `FieldOpRealized`, `GradCompatible` and `EmbedMem`. The proof pairs
`embedNorm_of`, where the compatibility `ξₖ Gⱼ = ξⱼ Gₖ` of the transforms `Gₖ` of `∂ₖf` gives
`|ofGrad f (ξ)|² = ∑ₖ |Gₖ(ξ)|²` and the Fourier transform is an isometry of `L²`, with
`embedLinear_of`, where `EmbedMem` makes `embedX f` equal to `ofGrad f`. -/
theorem embedNormLinear (h1 : FieldOpRealized) (h2 : GradCompatible) (h3 : EmbedMem) :
    EmbedNorm ∧ EmbedLinear :=
  ⟨Internal.EmbedNorm.embedNorm_of h1 h2 h3, Internal.EmbedNorm.embedLinear_of h3⟩

end Breakdown.Freq
