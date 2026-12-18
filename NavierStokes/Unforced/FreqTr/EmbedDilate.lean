/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FreqTr.Statements
public import PDE.Analysis.Complex.Definitions

/-!
# The embedding of fields exchanges the dilation of fields with the dilation of symbols

The symbol of the rescaled field `√μ f(√μ ·)` is the dilation `D_μ` of the symbol of `f`, so the
self-similar change of variables in physical space matches the dilation on `X`. The main result is
`Breakdown.Freq.embedDilate`: if `FieldOpRealized`, `DilationAlgebra` and `EmbedMem` hold, then
`dilX μ (embedX f) = embedX (dilateField μ f)` for `μ > 0` and every decay field `f`.
`NavierStokes.Unforced.FreqTr.Realization` uses it for the field `embed_dilate` of
`Breakdown.Freq.realization`, and `NavierStokes.Unforced.Torus.Main` uses it too.

## Motivation

Is the symbol of the rescaled field `√μ f(√μ ·)` the dilation `D_μ` of the symbol of `f`? The
notion of a realization asks for it (field `embed_dilate` of `Breakdown.Realization`), so that
the self-similar change of variables in physical space matches the abstract dilation. The
module serves the realization of the equations on the Fourier side (step 1 of the chain;
question `unforced`). Every headline chain reaches it.

## The idea

For a smooth divergence-free field `f` with the decay `|f| ≤ C/(1 + |y|)`,
`|∇f| ≤ C/(1 + |y|)²` (a decay field), the rescaled field is again a decay field, and
`∂ₖ(√μ f(√μ ·)) = μ (∂ₖf)(√μ ·)`. The Fourier transform of `g(s ·)` is `|s|⁻³ ĝ(·/s)`, so the
transform of each partial derivative is rescaled by `1/√μ` and multiplied by `1/√μ`. The
symbols `-i ξₖ/|ξ|` that assemble the embedding are homogeneous of degree zero, so they commute
with the rescaling. Hence `ofGrad (dilateField μ f) = dilL2 μ (ofGrad f)`, which is the claim
after restriction to `X`.

## Main results

* **all** `Breakdown.Freq.embedDilate`: for `μ > 0` and every decay field `f`,
  `dilX μ (embedX f) = embedX (dilateField μ f)`. Hypotheses: `FieldOpRealized`,
  `DilationAlgebra` and `EmbedMem`.
* **all** `Breakdown.Freq.Internal.EmbedDilate.ofGrad_dilate`: the same identity in `L²`,
  `ofGrad (dilateField μ f) = dilL2 μ (ofGrad f)`.
* **all** `Breakdown.Freq.Internal.EmbedDilate.gradHat_dilate`: the transform of `∂ₖ` of the
  rescaled field is `(√μ)⁻¹ • scaleOp (√μ)⁻¹` of the transform of `∂ₖf`.
* **all** `Breakdown.Freq.Internal.EmbedDilate.partialField_dilate`:
  `∂ₖ(dilateField μ f)(y) = μ (∂ₖf)(√μ y)`.
* **general lemma** `Breakdown.Freq.Internal.EmbedDilate.freqTr_scaleOp`: the Fourier transform on
  `L²` of `g(s ·)` is `|s⁻³|` times the transform of `g` at `·/s`, for `s ≠ 0`.
* **general lemma** `Breakdown.Freq.Internal.EmbedDilate.mult_scaleOp`: the multiplier with symbol
  `gradSymbol k` commutes with `scaleOp a` for `a > 0`.

There are 16 further lemmas and definitions.

## Relations

The hypotheses are statements of `NavierStokes.Unforced.FreqTr.Statements`.
`NavierStokes.Unforced.FreqTr.Realization` uses `Breakdown.Freq.embedDilate` for the field
`embed_dilate` of `Breakdown.Freq.realization` and for the rule of the velocity under dilation.
`NavierStokes.Unforced.Torus.Main` and `NavierStokes.Unforced.Weak.PhysicalIdentity` use the
theorem, and `NavierStokes.Unforced.Frac.RDecayEmbed` reuses the lemmas.

The module uses the shared lemma `Breakdown.Freq.memLp_partialField` of
`NavierStokes.Unforced.FreqTr.Basic`.

The module uses the shared lemmas `Breakdown.dilateDecay` of
`NavierStokes.Unforced.Base.Realization`.

## What stays open

Nothing inside the folder: `NavierStokes.Unforced.FreqTr.Realization` proves the hypotheses.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set Real
open scoped ENNReal ContDiff

noncomputable section

namespace Breakdown.Freq

namespace Internal.EmbedDilate

def scaleEquiv (a : ℝ) (ha : a ≠ 0) : Space ≃L[ℝ] Space :=
  (LinearEquiv.smulOfNeZero ℝ Space a ha).toContinuousLinearEquiv

theorem scaleEquiv_coe (a : ℝ) (ha : a ≠ 0) : (scaleEquiv a ha : Space → Space) = fun ξ => a • ξ := rfl

theorem scaleOp_ae (h1 : FieldOpRealized) {a : ℝ} (ha : a ≠ 0) (g : L2C) :
    (scaleOp a g : Space → Coef) =ᵐ[volume] fun ξ => (g : Space → Coef) (a • ξ) := by
  have := h1 (scaleEquiv a ha) (fun _ => ContinuousLinearMap.id ℝ Coef) 1 aestronglyMeasurable_const
    (fun _ => ContinuousLinearMap.norm_id_le) g
  rw [scaleEquiv_coe] at this
  simpa [scaleOp] using this

theorem ae_comp_smul {β : Type*} {a : ℝ} (ha : a ≠ 0) {u v : Space → β} (h : u =ᵐ[volume] v) :
    (fun ξ => u (a • ξ)) =ᵐ[volume] fun ξ => v (a • ξ) :=
  (Measure.quasiMeasurePreserving_smul volume ha).ae_eq_comp h

theorem gradSymbol_smul (k : Fin 3) {a : ℝ} (ha : 0 < a) (ξ : Space) :
    gradSymbol k (a • ξ) = gradSymbol k ξ := by
  simp only [gradSymbol, PiLp.smul_apply, smul_eq_mul, norm_smul, Real.norm_of_nonneg ha.le]
  push_cast
  rw [show Complex.I * ((a : ℂ) * ((ξ k : ℝ) : ℂ)) = (a : ℂ) * (Complex.I * ((ξ k : ℝ) : ℂ)) by ring,
    mul_div_mul_left _ _ (by exact_mod_cast ha.ne')]


theorem freqTr_comp_smul {s : ℝ} (hs : s ≠ 0) (f : Space → Coef) (ξ : Space) :
    FourierTransform.fourier (fun x => f (s • x)) ξ =
      |(s ^ 3)⁻¹| • FourierTransform.fourier f (s⁻¹ • ξ) := by
  rw [Real.fourier_eq, Real.fourier_eq]
  have key : ∀ x : Space, Real.fourierChar (-inner ℝ x ξ) • f (s • x) =
      (fun y : Space => Real.fourierChar (-inner ℝ y (s⁻¹ • ξ)) • f y) (s • x) := by
    intro x
    simp only [real_inner_smul_left, real_inner_smul_right]
    rw [← mul_assoc, inv_mul_cancel₀ hs, one_mul]
  calc ∫ x : Space, Real.fourierChar (-inner ℝ x ξ) • f (s • x)
      = ∫ x : Space, (fun y : Space => Real.fourierChar (-inner ℝ y (s⁻¹ • ξ)) • f y) (s • x) :=
        integral_congr_ae (Filter.Eventually.of_forall key)
    _ = _ := by
        have := Measure.integral_comp_smul (volume : Measure Space)
          (fun y : Space => Real.fourierChar (-inner ℝ y (s⁻¹ • ξ)) • f y) s
        rw [finrank_euclideanSpace_fin] at this
        exact this

/-- If `FieldOpRealized` holds, the Fourier transform on `L²` of `g(s ·)` is `|s⁻³|` times the
transform of `g` at `·/s`, for `s ≠ 0`. In symbols, `freqTrR (scaleOp s g) = |(s ^ 3)⁻¹| • scaleOp
s⁻¹ (freqTrR g)`. `FieldOpRealized` says that `fieldOp E F` acts as `f ↦ F ξ (f (E ξ))` for a linear
isomorphism `E` and a bounded measurable `F`, so that `scaleOp s g` is `g(s ·)`. -/
theorem freqTr_scaleOp (h1 : FieldOpRealized) {s : ℝ} (hs : s ≠ 0) (g : L2C) :
    freqTrR (scaleOp s g) = |(s ^ 3)⁻¹| • scaleOp s⁻¹ (freqTrR g) := by
  refine DenseRange.induction_on
    (SchwartzMap.denseRange_toLpCLM (F := Coef) (p := 2) ENNReal.ofNat_ne_top (μ := volume)) g ?_ ?_
  · exact isClosed_eq (freqTrR ∘L scaleOp s).continuous
      ((|(s ^ 3)⁻¹| • (scaleOp s⁻¹ ∘L freqTrR)) : L2C →L[ℝ] L2C).continuous
  intro φ
  rw [SchwartzMap.toLpCLM_apply]
  set ψ := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (scaleEquiv s hs) φ with hψ
  have e1 : scaleOp s (φ.toLp 2) = ψ.toLp 2 := by
    apply Lp.ext
    filter_upwards [scaleOp_ae h1 hs (φ.toLp 2), ae_comp_smul hs (φ.coeFn_toLp (p := 2) two_ne_zero), ψ.coeFn_toLp (p := 2) two_ne_zero]
      with ξ h₁ h₂ h₃
    rw [h₁, h₂, h₃]
    rfl
  have e2 : ∀ χ : SchwartzMap Space Coef, freqTrR (χ.toLp 2) = (FourierTransform.fourier χ).toLp 2 :=
    fun χ => SchwartzMap.toLp_fourier_eq χ
  rw [e1, e2, e2]
  apply Lp.ext
  filter_upwards [(FourierTransform.fourier ψ).coeFn_toLp (p := 2) two_ne_zero,
    Lp.coeFn_smul (|(s ^ 3)⁻¹|) (scaleOp s⁻¹ ((FourierTransform.fourier φ).toLp 2)),
    scaleOp_ae h1 (inv_ne_zero hs) ((FourierTransform.fourier φ).toLp 2),
    ae_comp_smul (inv_ne_zero hs) ((FourierTransform.fourier φ).coeFn_toLp (p := 2) two_ne_zero)] with ξ h₁ h₂ h₃ h₄
  rw [h₁, h₂, Pi.smul_apply, h₃, h₄, SchwartzMap.fourier_coe, SchwartzMap.fourier_coe]
  exact freqTr_comp_smul hs φ ξ

/-- For a decay field `f` and `μ > 0`, `∂ₖ(dilateField μ f)(y) = μ (∂ₖf)(√μ y)`. Here `∂ₖ` is
`partialField · k` and `dilateField μ f` is the rescaled field `√μ f(√μ ·)`. -/
theorem partialField_dilate {f : Space → Space} (hf : IsDecayField f) {μ : ℝ} (hμ : 0 < μ) (k : Fin 3) :
    partialField (dilateField μ f) k = fun y => μ • partialField f k (Real.sqrt μ • y) := by
  funext y
  have hdiff : Differentiable ℝ f := hf.1.differentiable (by simp)
  show fderiv ℝ (fun y => Real.sqrt μ • f (Real.sqrt μ • y)) y (unitVector k) = _
  rw [(hasFDerivAt_scaled hdiff (Real.sqrt μ) y).fderiv, Real.mul_self_sqrt hμ.le]
  rfl

theorem complexify_dilate (h1 : FieldOpRealized) {f : Space → Space} (hf : IsDecayField f) {μ : ℝ}
    (hμ : 0 < μ) (k : Fin 3) :
    complexify (toLpOrZero 2 (partialField (dilateField μ f) k)) =
      μ • scaleOp (Real.sqrt μ) (complexify (toLpOrZero 2 (partialField f k))) := by
  have m1 := memLp_partialField hf k
  have m2 := memLp_partialField (dilateDecay hf hμ) k
  have hs : Real.sqrt μ ≠ 0 := (Real.sqrt_pos.2 hμ).ne'
  simp only [toLpOrZero, dite_eq_left m1, dite_eq_left m2]
  unfold complexify
  apply Lp.ext
  filter_upwards [ContinuousLinearMap.coeFn_compLpL (p := 2) (μ := volume) complexifyVec (m2.toLp _),
    m2.coeFn_toLp,
    Lp.coeFn_smul μ (scaleOp (Real.sqrt μ) (ContinuousLinearMap.compLpL 2 volume complexifyVec (m1.toLp _))),
    scaleOp_ae h1 hs (ContinuousLinearMap.compLpL 2 volume complexifyVec (m1.toLp _)),
    ae_comp_smul hs (ContinuousLinearMap.coeFn_compLpL (p := 2) (μ := volume) complexifyVec (m1.toLp _)),
    ae_comp_smul hs m1.coeFn_toLp] with ξ a b c d e g
  rw [a, b, c, Pi.smul_apply, d, e, g, partialField_dilate hf hμ k]
  exact map_smul complexifyVec μ _

/-- If `FieldOpRealized` holds, then for a decay field `f` and `μ > 0`, `gradHat (dilateField μ f) k
= (√μ)⁻¹ • scaleOp (√μ)⁻¹ (gradHat f k)`. Here `gradHat f k` is the Fourier transform on `L²` of
`∂ₖf`, and `dilateField μ f` is the rescaled field `√μ f(√μ ·)`. -/
theorem gradHat_dilate (h1 : FieldOpRealized) {f : Space → Space} (hf : IsDecayField f) {μ : ℝ}
    (hμ : 0 < μ) (k : Fin 3) :
    gradHat (dilateField μ f) k = (Real.sqrt μ)⁻¹ • scaleOp (Real.sqrt μ)⁻¹ (gradHat f k) := by
  have hs : 0 < Real.sqrt μ := Real.sqrt_pos.2 hμ
  unfold gradHat
  rw [complexify_dilate h1 hf hμ k, map_smul, freqTr_scaleOp h1 hs.ne', smul_smul]
  congr 1
  have e : μ = Real.sqrt μ * Real.sqrt μ := (Real.mul_self_sqrt hμ.le).symm
  rw [abs_of_pos (by positivity)]
  set s := Real.sqrt μ
  clear_value s
  subst e
  field_simp

/-- If `FieldOpRealized` holds, the multiplier with symbol `gradSymbol k` commutes with `scaleOp a`
on `L²`, for `a > 0`. The multiplier is `fieldOp id (fun ξ => cmul (gradSymbol k ξ))`, and
`gradSymbol k ξ = -i ξₖ/‖ξ‖`. -/
theorem mult_scaleOp (h1 : FieldOpRealized) (k : Fin 3) {a : ℝ} (ha : 0 < a) (g : L2C) :
    fieldOp id (fun ξ => cmul (gradSymbol k ξ)) (scaleOp a g) =
      scaleOp a (fieldOp id (fun ξ => cmul (gradSymbol k ξ)) g) := by
  have hM : ∀ h : L2C, (fieldOp id (fun ξ => cmul (gradSymbol k ξ)) h : Space → Coef) =ᵐ[volume]
      fun ξ => cmul (gradSymbol k ξ) ((h : Space → Coef) ξ) := by
    intro h
    have := h1 (ContinuousLinearEquiv.refl ℝ Space) (fun ξ => cmul (gradSymbol k ξ)) 1
      (continuous_cmul.comp_aestronglyMeasurable (measurable_gradSymbol k).aestronglyMeasurable)
      (fun ξ => (norm_cmul_le _).trans (gradSymbol_norm_le k ξ)) h
    simpa using this
  apply Lp.ext
  filter_upwards [hM (scaleOp a g), scaleOp_ae h1 ha.ne' g,
    scaleOp_ae h1 ha.ne' (fieldOp id (fun ξ => cmul (gradSymbol k ξ)) g), ae_comp_smul ha.ne' (hM g)]
    with ξ h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, h₄, gradSymbol_smul k ha]

theorem dilL2_eq (h1 : FieldOpRealized) {μ : ℝ} (hμ : 0 < μ) (g : L2C) :
    dilL2 μ g = (Real.sqrt μ)⁻¹ • scaleOp (Real.sqrt μ)⁻¹ g := by
  have hc : (Real.sqrt μ)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.2 hμ).ne'
  have := h1 (scaleEquiv _ hc) (fun _ => (Real.sqrt μ)⁻¹ • ContinuousLinearMap.id ℝ Coef)
    ‖(Real.sqrt μ)⁻¹‖ aestronglyMeasurable_const
    (fun _ => by rw [norm_smul]; exact mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le) g
  rw [scaleEquiv_coe] at this
  unfold dilL2
  apply Lp.ext
  filter_upwards [this, Lp.coeFn_smul (Real.sqrt μ)⁻¹ (scaleOp (Real.sqrt μ)⁻¹ g), scaleOp_ae h1 hc g]
    with ξ a b c
  rw [a, b, Pi.smul_apply, c]
  rfl

/-- In `L²`, the symbol of the rescaled field `dilateField μ f` is `dilL2 μ` of the symbol of `f`.
That is `ofGrad (dilateField μ f) = dilL2 μ (ofGrad f)` for a decay field `f` and `μ > 0`, under
`FieldOpRealized`. The proof writes `dilL2 μ` as `(√μ)⁻¹ • scaleOp (√μ)⁻¹` with `dilL2_eq`, rescales
the transform of each partial derivative with `gradHat_dilate`, and moves `scaleOp` through the
multipliers `gradSymbol k` with `mult_scaleOp`. -/
theorem ofGrad_dilate (h1 : FieldOpRealized) {f : Space → Space} (hf : IsDecayField f) {μ : ℝ}
    (hμ : 0 < μ) : ofGrad (dilateField μ f) = dilL2 μ (ofGrad f) := by
  rw [dilL2_eq h1 hμ]
  change ∑ k : Fin 3, fieldOp id (fun ξ => cmul (gradSymbol k ξ)) (gradHat (dilateField μ f) k) =
    (Real.sqrt μ)⁻¹ • scaleOp (Real.sqrt μ)⁻¹
      (∑ k : Fin 3, fieldOp id (fun ξ => cmul (gradSymbol k ξ)) (gradHat f k))
  simp only [gradHat_dilate h1 hf hμ, map_smul, mult_scaleOp h1 _ (inv_pos.2 (Real.sqrt_pos.2 hμ)),
    map_sum, Finset.smul_sum]

end Internal.EmbedDilate

/-- The dilation of the symbol of a decay field `f` is the symbol of the rescaled field
`√μ f(√μ ·)`. That is `dilX μ (embedX f) = embedX (dilateField μ f)` for `μ > 0`, the statement
`EmbedDilate`, from `FieldOpRealized`, `DilationAlgebra` and `EmbedMem`. The proof notes that
`dilateField μ f` is again a decay field (`dilateDecay`), so by `EmbedMem` both embeddings are the
symbols `ofGrad`, replaces `dilX μ` by `dilL2 μ` with `DilationAlgebra`, and concludes with
`Internal.EmbedDilate.ofGrad_dilate`. -/
theorem embedDilate (h1 : FieldOpRealized) (h2 : DilationAlgebra) (h3 : EmbedMem) :
    EmbedDilate := by
  intro μ f hμ hf
  have hd := dilateDecay hf hμ
  apply Subtype.ext
  rw [h2.2.2.2.2 μ hμ]
  simp only [embedX, dite_eq_left (h3 f hf), dite_eq_left (h3 _ hd)]
  exact (Internal.EmbedDilate.ofGrad_dilate h1 hf hμ).symm


end Breakdown.Freq
