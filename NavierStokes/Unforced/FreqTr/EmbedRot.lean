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
# The embedding of fields exchanges the push-forward by an isometry with the rotation of symbols

A linear isometry `R` of `ℝ³` acts on fields by `(R_* f)(y) = R f(R⁻¹ y)`, and the symbol of `R_* f`
is the rotation `rotX R` of the symbol of `f`. The main result is `Breakdown.Freq.embedRot`: if
`FieldOpRealized`, `RotationAlgebra` and `EmbedMem` hold, then
`rotX R (embedX f) = embedX (pushForward R f)` for every `R` and every decay field `f`.
`NavierStokes.Unforced.FreqTr.Realization` uses it for the field `embed_rot` of
`Breakdown.Freq.realization`, and `NavierStokes.Unforced.Torus.Main` and
`NavierStokes.Unforced.Frac.POrbit` use it too.

## Motivation

A profile is periodic up to a linear isometry `R` of `ℝ³`, which acts on fields by
`(R_* f)(y) = R f(R⁻¹ y)`. Is the symbol of `R_* f` the rotation `rotX R` of the symbol of `f`?
The notion of a realization asks for it (field `embed_rot` of `Breakdown.Realization`). The
module serves the realization of the equations on the Fourier side (step 1 of the chain;
question `unforced`). Every headline chain reaches it.

## The idea

By the chain rule, `∂ₗ(R_* f)(y) = ∑ₖ (R⁻¹eₗ)ₖ R (∂ₖf)(R⁻¹y)`. The Fourier transform commutes
with `g ↦ A g(R⁻¹ ·)` for a constant complex linear map `A`; this is checked on Schwartz
functions and extended to `L²` by density. The symbols `-i ξₖ/|ξ|` transform like the
components of a vector: `∑ₗ gradSymbol l ξ · (R⁻¹eₗ)ₖ = gradSymbol k (R⁻¹ξ)`. Inserting both
facts into the definition of `ofGrad` gives `rotL2 R (ofGrad f) = ofGrad (R_* f)`. This also
shows that `ofGrad (R_* f)` lies in `Sig`, so the identity passes to the embedding.

## Main results

* **all** `Breakdown.Freq.embedRot`: for every linear isometry `R` and every decay field `f`,
  `rotX R (embedX f) = embedX (pushForward R f)`. Hypotheses: `FieldOpRealized`,
  `RotationAlgebra` and `EmbedMem`; `GradCompatible` is not used.
* **all** `Breakdown.Freq.Internal.EmbedRot.rotL2_ofGrad`: the identity in `L²`,
  `rotL2 R (ofGrad f) = ofGrad (pushForward R f)`.
* **all** `Breakdown.Freq.Internal.EmbedRot.gradHat_push`: the transform of `∂ₗ(R_* f)` as a
  combination of the rotated transforms of the `∂ₖf`.
* **general lemma** `Breakdown.Freq.Internal.EmbedRot.partialField_push`: the chain rule for the
  partial derivatives of `R_* f`, for a smooth `f`.
* **general lemma** `Breakdown.Freq.Internal.EmbedRot.symbol_rot`: the rule for the symbols
  `gradSymbol` under `R`.
* **general lemma** `Breakdown.Freq.Internal.EmbedRot.freqTr_rotComp`: the Fourier transform on `L²`
  commutes with `rotComp R A`.
* **definition** `Breakdown.Freq.Internal.EmbedRot.rotComp`: the operator `g ↦ A g(R⁻¹ ·)` on
  `L²`.
* **all** `Breakdown.Freq.Internal.EmbedRot.memLp_dir`: every directional derivative of a
  decay field is in `L²`.

There are 19 further lemmas and definitions.

## Relations

The hypotheses are statements of `NavierStokes.Unforced.FreqTr.Statements`.
`NavierStokes.Unforced.FreqTr.Realization` uses `Breakdown.Freq.embedRot` for the field
`embed_rot` of `Breakdown.Freq.realization` and for the rule of the velocity under rotation.
`NavierStokes.Unforced.Torus.Main`, `NavierStokes.Unforced.Frac.POrbit` and
`NavierStokes.Unforced.Frac.TorusApproximants` use the theorem, and
`NavierStokes.Unforced.CertTorus.ShiftCovariance` reuses lemmas.

## What stays open

Nothing inside the folder: `NavierStokes.Unforced.FreqTr.Realization` proves the hypotheses.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set Real
open scoped ENNReal ContDiff

noncomputable section

namespace Breakdown.Freq

open FourierTransform

namespace Internal.EmbedRot

/-- The operator `g ↦ A g(R⁻¹ ·)` on `L²`, for a linear isometry `R` of `ℝ³` and a constant complex
linear map `A`. -/
def rotComp (R : Space ≃ₗᵢ[ℝ] Space) (A : Coef →L[ℂ] Coef) (g : L2C) : L2C :=
  A.compLp (Lp.compMeasurePreserving R.symm (LinearIsometryEquiv.measurePreserving R.symm) g)

theorem coeFn_rotComp (R : Space ≃ₗᵢ[ℝ] Space) (A : Coef →L[ℂ] Coef) (g : L2C) :
    (rotComp R A g : Space → Coef) =ᵐ[volume] fun x => A (g (R.symm x)) := by
  unfold rotComp
  filter_upwards [A.coeFn_compLp (Lp.compMeasurePreserving R.symm (LinearIsometryEquiv.measurePreserving R.symm) g),
    Lp.coeFn_compMeasurePreserving g (LinearIsometryEquiv.measurePreserving R.symm)] with x h1 h2
  rw [h1, h2]
  rfl

theorem continuous_rotComp (R : Space ≃ₗᵢ[ℝ] Space) (A : Coef →L[ℂ] Coef) :
    Continuous (rotComp R A) := by
  unfold rotComp
  exact (A.compLpL 2 volume).continuous.comp
    (Lp.isometry_compMeasurePreserving (LinearIsometryEquiv.measurePreserving R.symm)).continuous

theorem freqTr_rapid_rot (R : Space ≃ₗᵢ[ℝ] Space) (A : Coef →L[ℂ] Coef)
    (φ : SchwartzMap Space Coef) (ξ : Space) :
    𝓕 (fun x => A (φ (R.symm x))) ξ = A (𝓕 (φ : Space → Coef) (R.symm ξ)) := by
  rw [Real.fourier_eq, Real.fourier_eq]
  have hint : Integrable (fun v : Space => 𝐞 (-inner ℝ v (R.symm ξ)) • φ v) :=
    (Real.fourierIntegral_convergent_iff (R.symm ξ)).2 (SchwartzMap.integrable φ)
  have hcv : ∫ v, 𝐞 (-inner ℝ v ξ) • A (φ (R.symm v)) =
      ∫ v, 𝐞 (-inner ℝ (R v) ξ) • A (φ (R.symm (R v))) :=
    ((LinearIsometryEquiv.measurePreserving R).integral_comp R.toHomeomorph.measurableEmbedding
      (fun v => 𝐞 (-inner ℝ v ξ) • A (φ (R.symm v)))).symm
  rw [hcv, ← A.integral_comp_comm hint]
  congr 1
  ext1 v
  simp only [LinearIsometryEquiv.symm_apply_apply]
  have h : inner ℝ (R v) ξ = inner ℝ v (R.symm ξ) := by
    rw [← R.inner_map_map v (R.symm ξ), LinearIsometryEquiv.apply_symm_apply]
  rw [h, Circle.smul_def, Circle.smul_def, A.map_smul]

/-- The Fourier transform on `L²` commutes with `rotComp R A`. -/
theorem freqTr_rotComp (R : Space ≃ₗᵢ[ℝ] Space) (A : Coef →L[ℂ] Coef) (g : L2C) :
    freqTrL2 (rotComp R A g) = rotComp R A (freqTrL2 g) := by
  refine DenseRange.induction_on
    (p := fun g : L2C => freqTrL2 (rotComp R A g) = rotComp R A (freqTrL2 g))
    (SchwartzMap.denseRange_toLpCLM (F := Coef) (μ := (volume : Measure Space))
      (p := 2) ENNReal.ofNat_ne_top) g ?_ ?_
  · exact isClosed_eq (freqTrL2.continuous.comp (continuous_rotComp R A))
      ((continuous_rotComp R A).comp freqTrL2.continuous)
  · intro φ
    simp only [SchwartzMap.toLpCLM_apply]
    set ψ : SchwartzMap Space Coef := SchwartzMap.postcompCLM A
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ R.symm.toContinuousLinearEquiv φ) with hψdef
    have hψ : ∀ x, ψ x = A (φ (R.symm x)) := fun x => rfl
    have h1 : rotComp R A (φ.toLp 2) = ψ.toLp 2 := by
      refine Lp.ext ?_
      have hc := (LinearIsometryEquiv.measurePreserving R.symm).quasiMeasurePreserving.ae_eq_comp
        (SchwartzMap.coeFn_toLp φ (p := 2) two_ne_zero (volume : Measure Space))
      filter_upwards [coeFn_rotComp R A (φ.toLp 2), SchwartzMap.coeFn_toLp ψ (p := 2) two_ne_zero (volume : Measure Space), hc]
        with x h2 h3 h4
      rw [h2, h3, hψ]
      simp only [Function.comp_apply] at h4
      rw [h4]
    have h5 : freqTrL2 (φ.toLp 2) = (𝓕 φ).toLp 2 := SchwartzMap.toLp_fourier_eq φ
    have h6 : freqTrL2 (ψ.toLp 2) = (𝓕 ψ).toLp 2 := SchwartzMap.toLp_fourier_eq ψ
    show freqTrL2 (rotComp R A (φ.toLp 2)) = rotComp R A (freqTrL2 (φ.toLp 2))
    rw [h1, h5, h6]
    refine Lp.ext ?_
    have hc := (LinearIsometryEquiv.measurePreserving R.symm).quasiMeasurePreserving.ae_eq_comp
      (SchwartzMap.coeFn_toLp (𝓕 φ) (p := 2) two_ne_zero (volume : Measure Space))
    filter_upwards [coeFn_rotComp R A ((𝓕 φ).toLp 2), SchwartzMap.coeFn_toLp (𝓕 ψ) (p := 2) two_ne_zero (volume : Measure Space), hc]
      with x h2 h3 h4
    rw [h2, h3]
    simp only [Function.comp_apply] at h4
    rw [h4, SchwartzMap.fourier_coe, SchwartzMap.fourier_coe]
    have hfun : (ψ : Space → Coef) = fun x => A (φ (R.symm x)) := funext hψ
    rw [hfun, freqTr_rapid_rot]


def rotCplx (R : Space ≃ₗᵢ[ℝ] Space) : Coef →L[ℂ] Coef :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => WithLp.toLp 2 (fun i => ∑ j : Fin 3, ((R (unitVector j) i : ℝ) : ℂ) * z j)
      map_add' := fun a b => by ext i; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c a => by
        ext i; simp [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring) }

theorem rotCplx_apply (R : Space ≃ₗᵢ[ℝ] Space) (z : Coef) : rotCplx R z = rotC R z := rfl

theorem complexifyVec_rot (R : Space ≃ₗᵢ[ℝ] Space) (v : Space) :
    complexifyVec (R v) = rotCplx R (complexifyVec v) := by
  conv_lhs => rw [vec_expand v]
  ext i
  simp [rotCplx, complexifyVec, map_smul, Fin.sum_univ_three, mul_comm]

/-- Every directional derivative of a decay field is in `L²`. -/
theorem memLp_dir (f : Space → Space) (hf : IsDecayField f) (w : Space) :
    MemLp (fun z => fderiv ℝ f z w) 2 volume := by
  obtain ⟨hs, -, C, hC⟩ := hf
  have hcont : Continuous (fun z => fderiv ℝ f z w) :=
    (hs.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdom : MemLp (fun z : Space => (C * ‖w‖) * (1 + ‖z‖) ^ (-(2 : ℝ))) 2 volume := by
    have hm : AEStronglyMeasurable (fun z : Space => (C * ‖w‖) * (1 + ‖z‖) ^ (-(2 : ℝ))) volume := by
      refine Continuous.aestronglyMeasurable ?_
      refine continuous_const.mul ?_
      exact (continuous_const.add continuous_norm).rpow_const
        (fun z => Or.inl (ne_of_gt (add_pos_of_pos_of_nonneg one_pos (norm_nonneg z))))
    refine (memLp_two_iff_integrable_sq hm).2 ?_
    have hi : Integrable (fun z : Space => (1 + ‖z‖) ^ (-(4 : ℝ))) volume :=
      integrable_one_add_norm (by simp; norm_num)
    refine (hi.const_mul ((C * ‖w‖) ^ 2)).congr (Filter.Eventually.of_forall fun z => ?_)
    have hp : (0 : ℝ) < 1 + ‖z‖ := by positivity
    have key : ((1 + ‖z‖) ^ (-(2 : ℝ))) ^ 2 = (1 + ‖z‖) ^ (-(4 : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hp.le]; norm_num
    have e : (C * ‖w‖ * (1 + ‖z‖) ^ (-(2 : ℝ))) ^ 2 =
        (C * ‖w‖) ^ 2 * ((1 + ‖z‖) ^ (-(2 : ℝ))) ^ 2 := by ring
    simp only
    rw [e, key]
  refine hdom.of_le hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
  have hp : (0 : ℝ) < 1 + ‖z‖ := by positivity
  have h1 := (hC z).2
  have h2 : ‖fderiv ℝ f z w‖ ≤ ‖fderiv ℝ f z‖ * ‖w‖ := ContinuousLinearMap.le_opNorm _ _
  have h3 : C / (1 + ‖z‖) ^ 2 = C * (1 + ‖z‖) ^ (-(2 : ℝ)) := by
    rw [Real.rpow_neg hp.le, div_eq_mul_inv]; norm_cast
  rw [Real.norm_eq_abs]
  refine le_trans ?_ (le_abs_self _)
  calc ‖fderiv ℝ f z w‖ ≤ ‖fderiv ℝ f z‖ * ‖w‖ := h2
    _ ≤ (C * (1 + ‖z‖) ^ (-(2 : ℝ))) * ‖w‖ := by rw [← h3]; gcongr
    _ = _ := by ring

/-- The chain rule for the partial derivatives of the push-forward `R_* f = pushForward R f` of a
smooth `f`: `∂ₗ(R_* f)(y) = ∑ₖ (R⁻¹eₗ)ₖ R (∂ₖf)(R⁻¹y)`. -/
theorem partialField_push (R : Space ≃ₗᵢ[ℝ] Space) (f : Space → Space) (hf : ContDiff ℝ ∞ f)
    (l : Fin 3) (y : Space) :
    partialField (pushForward R f) l y =
      ∑ k : Fin 3, (R.symm (unitVector l)) k • R (partialField f k (R.symm y)) := by
  have hd : DifferentiableAt ℝ f (R.symm y) := (hf.differentiable (by simp)) _
  have hder : HasFDerivAt (pushForward R f)
      ((R.toContinuousLinearEquiv : Space →L[ℝ] Space).comp
        ((fderiv ℝ f (R.symm y)).comp (R.symm.toContinuousLinearEquiv : Space →L[ℝ] Space))) y :=
    R.toContinuousLinearEquiv.hasFDerivAt.comp y
      (hd.hasFDerivAt.comp y R.symm.toContinuousLinearEquiv.hasFDerivAt)
  unfold partialField
  rw [hder.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv]
  conv_lhs => rw [vec_expand (R.symm (unitVector l))]
  simp [map_sum, map_smul]

/-- The symbols `gradSymbol` transform like the components of a vector under a linear isometry `R`:
`∑ₗ gradSymbol l ξ · (R⁻¹eₗ)ₖ = gradSymbol k (R⁻¹ξ)`. -/
theorem symbol_rot (R : Space ≃ₗᵢ[ℝ] Space) (ξ : Space) (k : Fin 3) :
    ∑ l : Fin 3, gradSymbol l ξ * (((R.symm (unitVector l)) k : ℝ) : ℂ) = gradSymbol k (R.symm ξ) := by
  have hk : (R.symm ξ) k = ∑ l : Fin 3, ξ l * (R.symm (unitVector l)) k := by
    conv_lhs => rw [vec_expand ξ]
    simp [map_sum, map_smul]
  unfold gradSymbol
  rw [hk, LinearIsometryEquiv.norm_map]
  push_cast
  rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  ring


theorem cmul_eq (c : ℂ) : cmul c = c • ContinuousLinearMap.id ℝ Coef := by
  ext1 z
  simp [cmul]

theorem norm_cmul_le (c : ℂ) (hc : ‖c‖ ≤ 1) : ‖cmul c‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun z => ?_)
  rw [cmul_eq]
  simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.coe_id', id_eq, norm_smul]
  exact mul_le_mul_of_nonneg_right hc (norm_nonneg _)


theorem memLp_push (R : Space ≃ₗᵢ[ℝ] Space) (f : Space → Space) (hf : IsDecayField f) (l : Fin 3) :
    MemLp (partialField (pushForward R f) l) 2 volume := by
  have he : partialField (pushForward R f) l = fun y =>
      ∑ k : Fin 3, (R.symm (unitVector l)) k • R (partialField f k (R.symm y)) :=
    funext (partialField_push R f hf.1 l)
  rw [he]
  refine memLp_finsetSum Finset.univ (fun k _ => ?_)
  have hk := (memLp_dir f hf (unitVector k)).comp_measurePreserving
    (LinearIsometryEquiv.measurePreserving R.symm)
  have hR : MemLp (fun y => R (partialField f k (R.symm y))) 2 volume :=
    (R.toContinuousLinearEquiv : Space →L[ℝ] Space).comp_memLp' hk
  exact hR.const_smul ((R.symm (unitVector l)) k)

theorem complexify_push (R : Space ≃ₗᵢ[ℝ] Space) (f : Space → Space) (hf : IsDecayField f) (l : Fin 3) :
    complexify (toLpOrZero 2 (partialField (pushForward R f) l)) =
      ∑ k : Fin 3, (R.symm (unitVector l)) k •
        rotComp R (rotCplx R) (complexify (toLpOrZero 2 (partialField f k))) := by
  refine Lp.ext ?_
  have hk : ∀ k : Fin 3, (fun y => (complexify (toLpOrZero 2 (partialField f k)) : Space → Coef) (R.symm y))
      =ᵐ[volume] fun y => complexifyVec (partialField f k (R.symm y)) := fun k =>
    (LinearIsometryEquiv.measurePreserving R.symm).quasiMeasurePreserving.ae_eq_comp
      (ae_complexify _ (memLp_dir f hf (unitVector k)))
  have hrc : ∀ k : Fin 3, (rotComp R (rotCplx R) (complexify (toLpOrZero 2 (partialField f k))) : Space → Coef)
      =ᵐ[volume] fun y => rotCplx R ((complexify (toLpOrZero 2 (partialField f k)) : Space → Coef) (R.symm y)) :=
    fun k => coeFn_rotComp R (rotCplx R) _
  have hsm : ∀ k : Fin 3, (((R.symm (unitVector l)) k • rotComp R (rotCplx R)
      (complexify (toLpOrZero 2 (partialField f k))) : L2C) : Space → Coef) =ᵐ[volume]
      (R.symm (unitVector l)) k • (rotComp R (rotCplx R)
      (complexify (toLpOrZero 2 (partialField f k))) : Space → Coef) := fun k => Lp.coeFn_smul _ _
  filter_upwards [ae_complexify _ (memLp_push R f hf l),
    coeFn_sum3 (fun k => (R.symm (unitVector l)) k • rotComp R (rotCplx R)
      (complexify (toLpOrZero 2 (partialField f k)))),
    ae_all_iff.2 hk, ae_all_iff.2 hrc, ae_all_iff.2 hsm] with y h1 h2 h3 h4 h5
  rw [h1, h2, partialField_push R f hf.1 l y, map_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [h5 k, Pi.smul_apply, h4 k, h3 k, map_smul, complexifyVec_rot]

theorem freqTrR_apply (x : L2C) : freqTrR x = freqTrL2 x := rfl

/-- For a decay field `f`, the transform of `∂ₗ(R_* f)` is a combination of the rotated transforms
of the `∂ₖf`. Precisely, `gradHat (pushForward R f) l = ∑ₖ (R⁻¹eₗ)ₖ • rotComp R (rotCplx R) (gradHat
f k)`. -/
theorem gradHat_push (R : Space ≃ₗᵢ[ℝ] Space) (f : Space → Space) (hf : IsDecayField f) (l : Fin 3) :
    gradHat (pushForward R f) l =
      ∑ k : Fin 3, (R.symm (unitVector l)) k • rotComp R (rotCplx R) (gradHat f k) := by
  unfold gradHat
  rw [complexify_push R f hf l, map_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [map_smul, freqTrR_apply, freqTr_rotComp, freqTrR_apply]


/-- In `L²`, the rotation `rotL2 R` of the symbol of a decay field `f` is the symbol of
`pushForward R f`. That is `rotL2 R (ofGrad f) = ofGrad (pushForward R f)` for every linear isometry
`R` of `ℝ³`, under `FieldOpRealized`. The proof compares the two sides almost everywhere:
`gradHat_push` writes the transform of `∂ₗ(R_* f)` at `ξ` as
`∑ₖ (R⁻¹eₗ)ₖ rotCplx R (gradHat f k (R⁻¹ξ))`, and `symbol_rot` turns `∑ₗ gradSymbol l ξ · (R⁻¹eₗ)ₖ`
into `gradSymbol k (R⁻¹ξ)`. -/
theorem rotL2_ofGrad (h1 : FieldOpRealized) (R : Space ≃ₗᵢ[ℝ] Space) (f : Space → Space)
    (hf : IsDecayField f) : rotL2 R (ofGrad f) = ofGrad (pushForward R f) := by
  refine Lp.ext ?_
  have hB := (LinearIsometryEquiv.measurePreserving R.symm).quasiMeasurePreserving.ae_eq_comp
    (ofGrad_ae h1 f)
  have hD : ∀ l : Fin 3, (gradHat (pushForward R f) l : Space → Coef) =ᵐ[volume]
      fun ξ => ∑ k : Fin 3, (R.symm (unitVector l)) k •
        rotCplx R ((gradHat f k : Space → Coef) (R.symm ξ)) := by
    intro l
    rw [gradHat_push R f hf l]
    have hsm : ∀ k : Fin 3, (((R.symm (unitVector l)) k • rotComp R (rotCplx R) (gradHat f k) : L2C) :
        Space → Coef) =ᵐ[volume]
        (R.symm (unitVector l)) k • (rotComp R (rotCplx R) (gradHat f k) : Space → Coef) :=
      fun k => Lp.coeFn_smul _ _
    have hrc : ∀ k : Fin 3, (rotComp R (rotCplx R) (gradHat f k) : Space → Coef) =ᵐ[volume]
        fun ξ => rotCplx R ((gradHat f k : Space → Coef) (R.symm ξ)) :=
      fun k => coeFn_rotComp R (rotCplx R) _
    filter_upwards [coeFn_sum3 (fun k => (R.symm (unitVector l)) k • rotComp R (rotCplx R) (gradHat f k)),
      ae_all_iff.2 hsm, ae_all_iff.2 hrc] with ξ h2 h3 h4
    rw [h2]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [h3 k, Pi.smul_apply, h4 k]
  filter_upwards [rotL2_realized h1 R (ofGrad f), hB, ofGrad_ae h1 (pushForward R f), ae_all_iff.2 hD]
    with ξ hA hB' hC hD'
  rw [hA, hC]
  simp only [Function.comp_apply] at hB'
  rw [hB']
  simp_rw [hD']
  rw [← rotCplx_apply, map_sum]
  simp_rw [Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [map_smul, ← symbol_rot R ξ k, Finset.sum_smul]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rw [mul_smul, Complex.coe_smul]

end Internal.EmbedRot

open Internal.EmbedRot in
/-- The rotation of the symbol of a decay field `f` is the symbol of the push-forward `R_* f`. That
is `rotX R (embedX f) = embedX (pushForward R f)` for every linear isometry `R` of `ℝ³`, the
statement `EmbedRot`, from `FieldOpRealized`, `RotationAlgebra` and `EmbedMem` (`GradCompatible` is
not used). The proof computes `rotX R (embedX f)` in `L²` as `ofGrad (pushForward R f)` with
`rotL2_ofGrad`, which also shows that this symbol is in `Sig`, so `embedX (pushForward R f)` is that
symbol. -/
theorem embedRot (h1 : FieldOpRealized) (h2 : RotationAlgebra) (h3 : EmbedMem) (_h4 : GradCompatible) :
    EmbedRot := by
  intro R f hf
  have hmem : ofGrad f ∈ Sig := h3 f hf
  have hE : embedX f = ⟨ofGrad f, hmem⟩ := by
    unfold embedX
    rw [dite_eq_left hmem]
  have hx : ((rotX R (embedX f) : X) : L2C) = ofGrad (pushForward R f) := by
    rw [(h2 R).1, hE]
    exact rotL2_ofGrad h1 R f hf
  have hmem' : ofGrad (pushForward R f) ∈ Sig := hx ▸ (rotX R (embedX f)).2
  have hE' : embedX (pushForward R f) = ⟨ofGrad (pushForward R f), hmem'⟩ := by
    unfold embedX
    rw [dite_eq_left hmem']
  rw [hE']
  exact Subtype.ext hx

end Breakdown.Freq
