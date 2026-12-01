/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Frac.StRealize
public import NavierStokes.Unforced.FreqTr.EmbedDilate
public import NavierStokes.Unforced.FreqTr.Realization
public import PDE.Analysis.Complex.Definitions
public import PDE.Analysis.Scalar.Inequalities

/-!
# The fractional dilation of a decaying field and of its embedding

## Motivation

The self-similar field of a profile is the scaled field
`scaleField α μ f = μ^{1-1/(2α)} f(μ^{1/(2α)} ·)` of a slice. In `Freq.X` the dilation is the
operator `fracDilX α μ`, defined on the Fourier side. This module proves that the two agree
on decay fields. It serves the realization of the fractional equations, in the analogue with
fractional dissipation (question `unforced`).

## The idea

A field `a f(s ·)` with `a, s > 0` is again a decay field: it is smooth and divergence free,
and the bounds `C/(1 + |y|)` and `C/(1 + |y|)²` hold with a new constant, because
`1 + r ≤ (1 + s⁻¹)(1 + s r)`. Its partial derivatives are `a s (∂ₖf)(s ·)`. The Fourier
transform turns the dilation of the argument by `s` into the dilation by `s⁻¹` with the
factor `s⁻³`. So the symbol of the gradient of the scaled field is the symbol of the
gradient of `f` with the amplitude `a s⁻²` and the argument scaled by `s⁻¹`. With
`a = μ^{1-1/(2α)}` and `s = μ^{1/(2α)}` this is the definition of `fracDilL2 α μ`: the
amplitude `μ^{1-3/(2α)}` and the argument scaled by `μ^{-1/(2α)}`.

## Main results

* **all** `Breakdown.Freq.decayFieldScale`: for `α > 0`, `DecayFieldScale α`: if `μ > 0` and
  `f` is a decay field, then `scaleField α μ f` is a decay field.
* **all** `Breakdown.Freq.fracEmbedDilate`: for `α > 0`, `FracDilationAlgebra α` and
  `DecayFieldScale α` imply `FracEmbedDilate α`: for `μ > 0` and a decay field `f`,
  `fracDilX α μ (embedX f) = embedX (scaleField α μ f)`.
* **general lemma** `Breakdown.FracInternal.isDecayField_ampScaled`: for a decay field `f` and
  `a, s > 0`, `y ↦ a • f (s • y)` is a decay field.
* **general lemma** `Breakdown.FracInternal.ofGrad_ampScaled`: for a decay field `f` and `a, s > 0`,
  `ofGrad (a f(s ·)) = (a s⁻¹ s⁻¹) • scaleOp s⁻¹ (ofGrad f)`.
* **general lemma** `Breakdown.FracInternal.ofGrad_scaleField`: for a decay field `f` and `μ > 0`,
  `ofGrad (scaleField α μ f) = fracDilL2 α μ (ofGrad f)`.

The other 7 public declarations are the derivative and the partial derivatives of the scaled
field, two elementary inequalities, the transforms of the scaled partial derivatives, and
`fracDilL2` written with `scaleOp`.

## Relations

The propositions are defined in `NavierStokes.Unforced.Frac.StRealize`; the module uses
`NavierStokes.Unforced.FreqTr.EmbedDilate`. Both end theorems are used by
`NavierStokes.Unforced.Frac.POrbit`, `NavierStokes.Unforced.Frac.PWeak`,
`NavierStokes.Unforced.Frac.RExports` and `NavierStokes.Unforced.Frac.TorusBlowupExports`.

## What stays open

Nothing beyond `Breakdown.Freq.FracDilationAlgebra`, which
`Breakdown.Freq.fracDilationAlgebra_holds` proves for `α > 1`.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set Real
open scoped ENNReal ContDiff

noncomputable section

namespace Breakdown.FracInternal

open Breakdown.Freq Breakdown.Freq.Internal.EmbedDilate

theorem hasFDerivAt_ampScaled {f : Space → Space} (hf : Differentiable ℝ f) (a s : ℝ) (y : Space) :
    HasFDerivAt (fun y => a • f (s • y)) ((a * s) • fderiv ℝ f (s • y)) y := by
  have h := ((hf (s • y)).hasFDerivAt.comp y ((hasFDerivAt_id y).const_smul s)).const_smul a
  have e : a • (fderiv ℝ f (s • y)).comp (s • ContinuousLinearMap.id ℝ Space) =
      (a * s) • fderiv ℝ f (s • y) := by
    ext v
    simp [smul_smul]
  rw [e] at h
  exact h

theorem isDecayField_ampScaled {f : Space → Space} (hf : IsDecayField f) {a s : ℝ} (ha : 0 < a)
    (hs : 0 < s) : IsDecayField (fun y => a • f (s • y)) := by
  obtain ⟨hcd, hdiv, C, hC⟩ := hf
  have hdiff : Differentiable ℝ f := hcd.differentiable (by simp)
  have hfd : ∀ y, fderiv ℝ (fun y => a • f (s • y)) y = (a * s) • fderiv ℝ f (s • y) :=
    fun y => (hasFDerivAt_ampScaled hdiff a s y).fderiv
  have hC0 : 0 ≤ C := by
    have := (hC 0).1
    simp only [norm_zero, add_zero, div_one] at this
    exact (norm_nonneg _).trans this
  refine ⟨(hcd.comp (contDiff_id.const_smul s)).const_smul a, fun y => ?_,
    a * (1 + s⁻¹) * C + a * s * (1 + s⁻¹) ^ 2 * C, fun y => ?_⟩
  · simp only [divergenceAt, hfd, FunLike.coe_smul, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul,
      ← Finset.mul_sum]
    have := hdiv (s • y)
    simp only [divergenceAt] at this
    rw [this, mul_zero]
  · have hn : ‖s • y‖ = s * ‖y‖ := by rw [norm_smul, Real.norm_of_nonneg hs.le]
    obtain ⟨b1, b2⟩ := div_one_add_mul_le_div_add ha hs hC0 (norm_nonneg y)
    obtain ⟨c1, c2⟩ := hC (s • y)
    rw [hn] at c1 c2
    constructor
    · rw [norm_smul, Real.norm_of_nonneg ha.le]
      exact (mul_le_mul_of_nonneg_left c1 ha.le).trans b1
    · rw [hfd, norm_smul, Real.norm_of_nonneg (mul_nonneg ha.le hs.le)]
      exact (mul_le_mul_of_nonneg_left c2 (mul_nonneg ha.le hs.le)).trans b2

theorem partialField_ampScaled {f : Space → Space} (hf : IsDecayField f) (a s : ℝ) (k : Fin 3) :
    partialField (fun y => a • f (s • y)) k = fun y => (a * s) • partialField f k (s • y) := by
  funext y
  have hdiff : Differentiable ℝ f := hf.1.differentiable (by simp)
  show fderiv ℝ (fun y => a • f (s • y)) y (unitVector k) = _
  rw [(hasFDerivAt_ampScaled hdiff a s y).fderiv]
  rfl

theorem complexify_ampScaled {f : Space → Space} (hf : IsDecayField f) {a s : ℝ} (ha : 0 < a)
    (hs : 0 < s) (k : Fin 3) :
    complexify (toLpOrZero 2 (partialField (fun y => a • f (s • y)) k)) =
      (a * s) • Freq.Internal.scaleOp s (complexify (toLpOrZero 2 (partialField f k))) := by
  have m1 := Freq.memLp_partialField hf k
  have m2 := Freq.memLp_partialField (isDecayField_ampScaled hf ha hs) k
  simp only [toLpOrZero, dite_eq_left m1, dite_eq_left m2]
  unfold complexify
  apply Lp.ext
  filter_upwards [ContinuousLinearMap.coeFn_compLpL (p := 2) (μ := volume) complexifyVec (m2.toLp _),
    m2.coeFn_toLp,
    Lp.coeFn_smul (a * s) (Freq.Internal.scaleOp s (ContinuousLinearMap.compLpL 2 volume complexifyVec (m1.toLp _))),
    scaleOp_ae Breakdown.Freq.fieldOpRealized hs.ne' (ContinuousLinearMap.compLpL 2 volume complexifyVec (m1.toLp _)),
    ae_comp_smul hs.ne' (ContinuousLinearMap.coeFn_compLpL (p := 2) (μ := volume) complexifyVec (m1.toLp _)),
    ae_comp_smul hs.ne' m1.coeFn_toLp] with ξ h₁ h₂ h₃ h₄ h₅ h₆
  rw [h₁, h₂, h₃, Pi.smul_apply, h₄, h₅, h₆, partialField_ampScaled hf a s k]
  exact map_smul complexifyVec (a * s) _

theorem gradHat_ampScaled {f : Space → Space} (hf : IsDecayField f) {a s : ℝ} (ha : 0 < a)
    (hs : 0 < s) (k : Fin 3) :
    gradHat (fun y => a • f (s • y)) k = (a * s⁻¹ * s⁻¹) • Freq.Internal.scaleOp s⁻¹ (gradHat f k) := by
  unfold gradHat
  rw [complexify_ampScaled hf ha hs k, map_smul, freqTr_scaleOp Breakdown.Freq.fieldOpRealized hs.ne',
    smul_smul]
  congr 1
  rw [abs_of_pos (by positivity)]
  field_simp

theorem ofGrad_ampScaled {f : Space → Space} (hf : IsDecayField f) {a s : ℝ} (ha : 0 < a)
    (hs : 0 < s) :
    ofGrad (fun y => a • f (s • y)) = (a * s⁻¹ * s⁻¹) • Freq.Internal.scaleOp s⁻¹ (ofGrad f) := by
  change ∑ k : Fin 3, fieldOp id (fun ξ => cmul (gradSymbol k ξ)) (gradHat (fun y => a • f (s • y)) k) =
    (a * s⁻¹ * s⁻¹) • Freq.Internal.scaleOp s⁻¹
      (∑ k : Fin 3, fieldOp id (fun ξ => cmul (gradSymbol k ξ)) (gradHat f k))
  simp only [gradHat_ampScaled hf ha hs, map_smul, mult_scaleOp Breakdown.Freq.fieldOpRealized _ (inv_pos.2 hs),
    map_sum, Finset.smul_sum]

theorem fracDilL2_eq (α : ℝ) {μ : ℝ} (hμ : 0 < μ) (g : L2C) :
    fracDilL2 α μ g = (μ ^ (1 - 3 / (2 * α))) • Freq.Internal.scaleOp (μ ^ (-(1 / (2 * α)))) g := by
  have hc : μ ^ (-(1 / (2 * α))) ≠ 0 := (Real.rpow_pos_of_pos hμ _).ne'
  have := Breakdown.Freq.fieldOpRealized (scaleEquiv _ hc)
    (fun _ => (μ ^ (1 - 3 / (2 * α))) • ContinuousLinearMap.id ℝ Coef)
    ‖μ ^ (1 - 3 / (2 * α))‖ aestronglyMeasurable_const
    (fun _ => by rw [norm_smul]; exact mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le) g
  rw [scaleEquiv_coe] at this
  unfold fracDilL2
  apply Lp.ext
  filter_upwards [this, Lp.coeFn_smul (μ ^ (1 - 3 / (2 * α))) (Freq.Internal.scaleOp (μ ^ (-(1 / (2 * α)))) g),
    scaleOp_ae Breakdown.Freq.fieldOpRealized hc g] with ξ h₁ h₂ h₃
  rw [h₁, h₂, Pi.smul_apply, h₃]
  rfl

theorem ofGrad_scaleField (α : ℝ) {f : Space → Space} (hf : IsDecayField f) {μ : ℝ} (hμ : 0 < μ) :
    ofGrad (scaleField α μ f) = fracDilL2 α μ (ofGrad f) := by
  have hs : 0 < μ ^ (1 / (2 * α)) := Real.rpow_pos_of_pos hμ _
  have ha : 0 < μ ^ (1 - 1 / (2 * α)) := Real.rpow_pos_of_pos hμ _
  rw [fracDilL2_eq α hμ]
  unfold scaleField
  rw [ofGrad_ampScaled hf ha hs]
  have e1 : (μ ^ (1 / (2 * α)))⁻¹ = μ ^ (-(1 / (2 * α))) := (Real.rpow_neg hμ.le _).symm
  have e2 : μ ^ (1 - 1 / (2 * α)) * (μ ^ (1 / (2 * α)))⁻¹ * (μ ^ (1 / (2 * α)))⁻¹ =
      μ ^ (1 - 3 / (2 * α)) := by
    rw [e1, ← Real.rpow_add hμ, ← Real.rpow_add hμ]
    congr 1
    ring
  rw [e2, e1]

end Breakdown.FracInternal

namespace Breakdown.Freq

theorem decayFieldScale (α : ℝ) (_hα : 0 < α) : DecayFieldScale α := by
  intro μ f hμ hf
  exact FracInternal.isDecayField_ampScaled hf (Real.rpow_pos_of_pos hμ _) (Real.rpow_pos_of_pos hμ _)

theorem fracEmbedDilate (α : ℝ) (_hα : 0 < α) (h1 : FracDilationAlgebra α) (h2 : DecayFieldScale α) :
    FracEmbedDilate α := by
  intro μ f hμ hf
  have hd := h2 μ f hμ hf
  apply Subtype.ext
  rw [h1.2.2.2.2 μ hμ]
  simp only [embedX, dite_eq_left (embedMem_holds f hf), dite_eq_left (embedMem_holds _ hd)]
  exact (FracInternal.ofGrad_scaleField α hf hμ).symm

end Breakdown.Freq
