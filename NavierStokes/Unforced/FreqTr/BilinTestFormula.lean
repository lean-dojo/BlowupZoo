/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FreqTr.Statements
import PDE.Analysis.MeasureTheory.Integral.CollarEstimate
public import PDE.Analysis.Complex.Definitions
public import PDE.Analysis.ENNReal.Basic

/-!
# A formula for the bilinear term when one argument is a test field

For a test field `φ` and `τ > 0`, the bilinear term `K τ (φ, v)` is `-½ heatDivFree τ (A_φ v)`, with
`A_φ v = ∑ⱼ (φⱼ ∂ⱼv + vⱼ ∂ⱼφ)` in `L²` and `heatDivFree τ` the Fourier transform, then the factor
`2π|ξ| e^{-4π² τ |ξ|²}`, then the projection on `X`. This is `Breakdown.Freq.bilinTestFormula`,
which proves `BilinTestFormula` from `BilinExists`, `VelocityExists` and `FieldOpRealized`.
`NavierStokes.Unforced.FreqTr.Realization` passes the formula to `Breakdown.Freq.bilinCompact`.

## Motivation

What is `K τ (φ, v)` when `φ` is a smooth, compactly supported, divergence-free field? An
explicit formula is needed for the compactness of the bilinear term
(`Breakdown.Freq.bilinCompact`), and the folders `Torus` and `CertTorus` reuse it. The module
serves the realization of the equations on the Fourier side (step 1 of the chain;
question `unforced`). Every headline chain reaches it.

## The idea

For a test field `φ` and `v` in `X` put `A_φ v = ∑ⱼ (φⱼ ∂ⱼv + vⱼ ∂ⱼφ)`, a field in `L²`. Then
`T(φ, v, w) + T(v, φ, w) = ⟨A_φ v, w⟩` for every `w` in `L²`, because the velocity and the
derivatives of the symbol of `φ` are `φ` and `∂ⱼφ` almost everywhere. The operator
`heatDivFree τ : L² → X` (Fourier transform, multiplication by `2π|ξ| e^{-4π² τ |ξ|²}`,
projection on `X`) is the adjoint of `phiX τ`: `⟨heatDivFree τ g, ψ⟩ = ⟨g, phiX τ ψ⟩`. With the
definition of the bilinear term by duality this gives `K τ (φ, v) = -½ heatDivFree τ (A_φ v)`.

## Main results

* **all** `Breakdown.Freq.bilinTestFormula`: for a test field `φ`, `τ > 0` and `v` in `X`,
  `bilinX τ (embedX φ) v = -(1/2) • heatDivFree τ (advectTest φ v)`. Hypotheses: `BilinExists`,
  `VelocityExists` and `FieldOpRealized`; two further ones are not used.
* **all** `Breakdown.Freq.Internal.BilinTestFormula.heatDivFree_inner`:
  `⟨heatDivFree τ g, ψ⟩ = ⟨g, phiX τ ψ⟩` for `τ > 0`, `g` in `L²` and `ψ` in `X`.
* **all** `Breakdown.Freq.Internal.BilinTestFormula.trilinear_sum`: the identity
  `T(φ, v, w) + T(v, φ, w) = ⟨advectTest φ v, w⟩` for a test field `φ` and `w` in `L²`.
* **all** `Breakdown.Freq.velocity_test` (in `NavierStokes.Unforced.FreqTr.Statements`),
  `Breakdown.Freq.Internal.BilinTestFormula.partial_test`: for a test field `φ`, the velocity and
  the derivatives of `embedX φ` are `φ` and `∂ⱼφ` almost everywhere.
* **general lemma** `Breakdown.Freq.Internal.BilinTestFormula.test_memLp`,
  `Breakdown.Freq.Internal.BilinTestFormula.partialField_memLp`: a test field and its partial
  derivatives are in every `L^p`.

There are 13 further public lemmas and nine private ones.

* **general lemma** `Breakdown.Freq.phi_ae`, in the last section of the file: basic facts that
  several modules use. Each has its own docstring.

## Relations

The hypotheses are statements of `NavierStokes.Unforced.FreqTr.Statements`.
`NavierStokes.Unforced.FreqTr.Realization` feeds the formula into `Breakdown.Freq.bilinCompact`
and closes it as `Breakdown.Freq.bilinTestFormula_holds`. Modules of `Torus`
(`NavierStokes.Unforced.Torus.CompareHeatDivFree`, `NavierStokes.Unforced.Torus.ShellR3`, the
heat comparison), of `CertTorus` (`NavierStokes.Unforced.CertTorus.BilinSymbol`,
`NavierStokes.Unforced.CertTorus.BilinTestKernel`) and of `FracCert` reuse the lemmas.

The module uses the shared lemma `Breakdown.Freq.symbol_ae` of
`NavierStokes.Unforced.FreqTr.Statements`.

The module uses the shared lemmas `Breakdown.Freq.toLpOrZero_ae` of
`NavierStokes.Unforced.FreqTr.Basic`.

## What stays open

Nothing inside the folder: `NavierStokes.Unforced.FreqTr.Realization` proves the hypotheses.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set Real
open scoped ENNReal ContDiff

noncomputable section

namespace Breakdown.Freq

namespace Internal.BilinTestFormula

theorem test_memLp {φ : Space → Space} (hφ : IsTestField φ) (p : ℝ≥0∞) : MemLp φ p volume :=
  hφ.1.continuous.memLp_of_hasCompactSupport hφ.2.1


theorem gradSymbol_eq (k : Fin 3) (ξ : Space) : gradSymbol k ξ = -derivSymbol k ξ := rfl

theorem ofGrad_zero : ofGrad (0 : Space → Space) = 0 := by
  have h0 : ∀ k, partialField (0 : Space → Space) k = 0 := by
    intro k
    funext x
    simp [partialField]
  have h1 : toLpOrZero 2 (0 : Space → Space) = 0 := by
    unfold toLpOrZero
    rw [dite_eq_left MemLp.zero]
    exact MemLp.toLp_zero _
  simp [ofGrad, h0, h1]

theorem ofGrad_mem_of_test (h2 : VelocityExists) {φ : Space → Space} (hφ : IsTestField φ) :
    ofGrad φ ∈ Sig := by
  by_contra hm
  have he : embedX φ = 0 := by
    unfold embedX
    rw [dite_eq_right hm]
  have hv := velocity_test h2 hφ
  rw [he, map_zero] at hv
  have hz : (fun _ => 0 : Space → Space) = φ := by
    rw [← Continuous.ae_eq_iff_eq volume continuous_const hφ.1.continuous]
    exact (Lp.coeFn_zero _ _ _).symm.trans hv
  apply hm
  rw [← hz]
  exact ofGrad_zero ▸ zero_mem _

theorem partialField_memLp {φ : Space → Space} (hφ : IsTestField φ) (k : Fin 3) (p : ℝ≥0∞) :
    MemLp (partialField φ k) p volume := by
  have hc : Continuous (partialField φ k) :=
    (hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hs : HasCompactSupport (partialField φ k) :=
    (hφ.2.1.fderiv (𝕜 := ℝ)).comp_left (g := fun L : Space →L[ℝ] Space => L (unitVector k)) (by simp)
  exact hc.memLp_of_hasCompactSupport hs

open SchwartzMap FourierTransform LineDeriv in
theorem gradHat_ae {φ : Space → Space} (hφ : IsTestField φ) (S : 𝓢(Space, Coef))
    (hS : ∀ x, S x = complexifyVec (φ x)) (k : Fin 3) :
    (freqTrR (complexify (toLpOrZero 2 (partialField φ k))) : Space → Coef) =ᵐ[volume]
      fun ξ => (2 * π * Complex.I) • ((ξ k : ℝ) • (𝓕 S) ξ) := by
  have hSf : (S : Space → Coef) = fun x => complexifyVec (φ x) := funext hS
  have e1 : complexify (toLpOrZero 2 (partialField φ k)) = (∂_{unitVector k} S).toLp 2 := by
    apply Lp.ext
    filter_upwards [ContinuousLinearMap.coeFn_compLpL (p := 2) (μ := volume) complexifyVec
        (toLpOrZero 2 (partialField φ k)), toLpOrZero_ae (partialField_memLp hφ k 2),
        SchwartzMap.coeFn_toLp (∂_{unitVector k} S) (p := 2) two_ne_zero volume] with x h1 h2 h3
    rw [complexify, h1, h2, h3, lineDerivOp_apply_eq_fderiv, hSf]
    have hd : HasFDerivAt (fun x => complexifyVec (φ x)) (complexifyVec.comp (fderiv ℝ φ x)) x :=
      complexifyVec.hasFDerivAt.comp x ((hφ.1.differentiable (by simp) x).hasFDerivAt)
    rw [hd.fderiv]
    rfl
  have e2 : freqTrR ((∂_{unitVector k} S).toLp 2) = (𝓕 (∂_{unitVector k} S)).toLp 2 :=
    SchwartzMap.toLp_fourier_eq _
  rw [e1, e2]
  filter_upwards [SchwartzMap.coeFn_toLp (𝓕 (∂_{unitVector k} S)) (p := 2) two_ne_zero volume] with ξ h
  rw [h, fourier_lineDerivOp_eq]
  have hg : (fun x : Space => inner ℝ x (unitVector k)).HasTemperateGrowth :=
    ((innerSL ℝ).flip (unitVector k)).hasTemperateGrowth
  rw [smul_apply, smulLeftCLM_apply_apply hg]
  simp [unitVector, EuclideanSpace.inner_single_right]

open SchwartzMap FourierTransform in
theorem partial_test (h2 : VelocityExists) (h3 : FieldOpRealized) {φ : Space → Space}
    (hφ : IsTestField φ) (j : Fin 3) :
    (partialX j (embedX φ) : Space → Space) =ᵐ[volume] partialField φ j := by
  have hm := ofGrad_mem_of_test h2 hφ
  have he : (embedX φ : L2C) = ofGrad φ := by
    unfold embedX
    rw [dite_eq_left hm]
  let S : 𝓢(Space, Coef) :=
    (hφ.2.1.comp_left (g := complexifyVec) (map_zero _)).toSchwartzMap
      (complexifyVec.contDiff.comp hφ.1)
  have hS : ∀ x, S x = complexifyVec (φ x) := fun x => rfl
  set y : Fin 3 → L2C := fun k => freqTrR (complexify (toLpOrZero 2 (partialField φ k))) with hy
  set G : Fin 3 → L2C := fun k => fieldOp id (fun ξ => cmul (gradSymbol k ξ)) (y k) with hG
  have hsum : ofGrad φ = G 0 + G 1 + G 2 := by
    simp only [ofGrad, Fin.sum_univ_three, hG, hy]
  have hGk : ∀ k, (G k : Space → Coef) =ᵐ[volume] fun ξ => gradSymbol k ξ • (y k) ξ := fun k =>
    symbol_ae h3 (gradSymbol k) (measurable_derivSymbol k).neg
      (fun ξ => by rw [gradSymbol_eq, norm_neg]; exact norm_derivSymbol_le k ξ) (y k)
  have key : fieldOp id (fun ξ => cmul (derivSymbol j ξ)) (ofGrad φ) = y j := by
    apply Lp.ext
    rw [hsum]
    filter_upwards [symbol_ae h3 (derivSymbol j) (measurable_derivSymbol j) (norm_derivSymbol_le j)
        (G 0 + G 1 + G 2), Lp.coeFn_add (G 0 + G 1) (G 2), Lp.coeFn_add (G 0) (G 1),
        hGk 0, hGk 1, hGk 2, gradHat_ae hφ S hS 0, gradHat_ae hφ S hS 1, gradHat_ae hφ S hS 2,
        gradHat_ae hφ S hS j, Measure.ae_ne volume 0] with ξ hD ha1 ha2 hg0 hg1 hg2 hy0 hy1 hy2 hyj hξ
    rw [hD, ha1, Pi.add_apply, ha2, Pi.add_apply, hg0, hg1, hg2]
    simp only [hy]
    rw [hy0, hy1, hy2, hyj]
    simp only [← Complex.coe_smul, smul_smul, ← add_smul]
    congr 1
    have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
    have hr : ((‖ξ‖ : ℝ) : ℂ) ^ 2 = ((ξ 0 : ℝ) : ℂ) ^ 2 + ((ξ 1 : ℝ) : ℂ) ^ 2 + ((ξ 2 : ℝ) : ℂ) ^ 2 := by
      have : ‖ξ‖ ^ 2 = (ξ 0) ^ 2 + (ξ 1) ^ 2 + (ξ 2) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      exact_mod_cast this
    have hr0 : ((‖ξ‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hξ
    unfold derivSymbol gradSymbol
    trans 2 * (π : ℂ) * Complex.I * ((ξ j : ℝ) : ℂ) * (-(Complex.I * Complex.I)) *
      ((((ξ 0 : ℝ) : ℂ) ^ 2 + ((ξ 1 : ℝ) : ℂ) ^ 2 + ((ξ 2 : ℝ) : ℂ) ^ 2) / ((‖ξ‖ : ℝ) : ℂ) ^ 2)
    · ring
    · rw [hI, ← hr, div_self (pow_ne_zero 2 hr0)]
      ring
  have hpx : partialX j (embedX φ) = realPart (complexify (toLpOrZero 2 (partialField φ j))) := by
    simp only [partialX, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, he, key, hy]
    simp [toPhys, freqTrInvR, freqTrR]
  rw [hpx]
  filter_upwards [ContinuousLinearMap.coeFn_compLpL (p := 2) (μ := volume) realVec
      (complexify (toLpOrZero 2 (partialField φ j))),
    ContinuousLinearMap.coeFn_compLpL (p := 2) (μ := volume) complexifyVec
      (toLpOrZero 2 (partialField φ j)), toLpOrZero_ae (partialField_memLp hφ j 2)] with x h1 h2 h3
  rw [realPart, h1, complexify, h2, h3, realVec_complexifyVec]



private def freqTrRealIsometry : L2C ≃ₗᵢ[ℝ] L2C :=
  { freqTrL2.toLinearEquiv.restrictScalars ℝ with norm_map' := freqTrL2.norm_map }

private theorem inner_freqTrR (a b : L2C) :
    inner ℝ (freqTrR a) b = inner ℝ a (freqTrInvR b) :=
  freqTrRealIsometry.inner_map_eq_flip a b

/-- If `FieldOpRealized` holds, `⟨heatDivFree τ g, ψ⟩ = ⟨g, phiX τ ψ⟩` for `τ > 0`, `g` in `L²` and
`ψ` in `X`. -/
theorem heatDivFree_inner (h3 : FieldOpRealized) {τ : ℝ} (hτ : 0 < τ) (g : L2R) (ψ : X) :
    inner ℝ (heatDivFree τ g) ψ = inner ℝ g (phiX τ ψ) := by
  set M := fieldOp id (fun ξ => phiFactor τ ξ • ContinuousLinearMap.id ℝ Coef) with hMdef
  have hM : ∀ f : L2C, (M f : Space → Coef) =ᵐ[volume] fun ξ => phiFactor τ ξ • f ξ := by
    intro f
    have hc : Continuous (fun ξ : Space => phiFactor τ ξ • ContinuousLinearMap.id ℝ Coef) := by
      unfold phiFactor; fun_prop
    have := fieldOp_id_ae h3 hc.aestronglyMeasurable (norm_phiFactor_smul_le hτ) f
    simpa using this
  have hsa : ∀ a b : L2C, inner ℝ (M a) b = inner ℝ a (M b) := by
    intro a b
    rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hM a, hM b] with x ha hb
    rw [ha, hb, real_inner_smul_left, real_inner_smul_right]
  have hproj : ∀ w : L2C, inner ℝ (projX w) ψ = inner ℝ w (ψ : L2C) := fun w =>
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right ψ w
  show inner ℝ (projX (M (freqTrR (complexify g)))) ψ = inner ℝ g (realPart (freqTrInvR (M ψ)))
  rw [hproj, hsa, inner_freqTrR, inner_complexify]


/-- If `VelocityExists` and `FieldOpRealized` hold, `T(embedX φ, v, w) + T(v, embedX φ, w) =
⟨advectTest φ v, w⟩` with `T = trilinear`. Here `φ` is a test field, `v` is in `X` and `w` is in
`L²`. -/
theorem trilinear_sum (h2 : VelocityExists) (h3 : FieldOpRealized) {φ : Space → Space}
    (hφ : IsTestField φ) (v : X) (w : L2R) :
    trilinear (embedX φ) v (w : Space → Space) + trilinear v (embedX φ) (w : Space → Space) =
      inner ℝ (advectTest φ v) w := by
  have hT1 : ∀ j : Fin 3, MemLp (fun x => φ x j • (partialX j v : Space → Space) x) 2 volume :=
    fun j => (MeasureTheory.MemLp.eval_piLp (test_memLp hφ ⊤) j).smul (Lp.memLp (partialX j v))
  have hT2 : ∀ j : Fin 3, MemLp (fun x => (velocity v : Space → Space) x j • partialField φ j x)
      2 volume := by
    intro j
    have := holderTriple_six_three_two
    exact (MeasureTheory.MemLp.eval_piLp (Lp.memLp (velocity v)) j).smul (partialField_memLp hφ j 3)
  have hA : MemLp (fun x => ∑ j : Fin 3, (φ x j • (partialX j v : Space → Space) x +
      (velocity v : Space → Space) x j • partialField φ j x)) 2 volume :=
    memLp_finsetSum Finset.univ (fun j _ => (hT1 j).add (hT2 j))
  have hadv := toLpOrZero_ae hA
  have hw : MemLp (w : Space → Space) 2 volume := Lp.memLp w
  have e1 : trilinear (embedX φ) v (w : Space → Space) =
      ∫ x, ∑ j : Fin 3, inner ℝ (φ x j • (partialX j v : Space → Space) x) (w x) := by
    unfold trilinear
    apply integral_congr_ae
    filter_upwards [velocity_test h2 hφ] with x hx
    simp only [hx, real_inner_smul_left]
  have e2 : trilinear v (embedX φ) (w : Space → Space) =
      ∫ x, ∑ j : Fin 3, inner ℝ ((velocity v : Space → Space) x j • partialField φ j x) (w x) := by
    unfold trilinear
    apply integral_congr_ae
    filter_upwards [ae_all_iff.2 (fun j => partial_test h2 h3 hφ j)] with x hx
    simp only [hx, real_inner_smul_left]
  rw [e1, e2, ← integral_add (integrable_finsetSum _ (fun j _ => MeasureTheory.integrable_inner_of_memLp_two (hT1 j) hw))
    (integrable_finsetSum _ (fun j _ => MeasureTheory.integrable_inner_of_memLp_two (hT2 j) hw)),
    MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hadv] with x hx
  unfold advectTest
  rw [hx, sum_inner, ← Finset.sum_add_distrib]
  simp only [inner_add_left]

end Internal.BilinTestFormula

open Internal.BilinTestFormula in
/-- If `BilinExists`, `VelocityExists` and `FieldOpRealized` hold, then `BilinTestFormula` holds.
That is, for a test field `φ`, `τ > 0` and `v` in `X`, `bilinX τ (embedX φ) v = -(1/2) • heatDivFree
τ (advectTest φ v)`. The two further hypotheses, `TrilinearBound` and `PartialNormLe`, are not used
in the proof. -/
theorem bilinTestFormula (h1 : BilinExists) (h2 : VelocityExists) (h3 : FieldOpRealized)
    (_h4 : TrilinearBound) (_h5 : PartialNormLe) : BilinTestFormula := by
  intro φ hφ τ hτ v
  apply ext_inner_right ℝ
  intro ψ
  rw [Internal.bilinX_spec h1 hτ, real_inner_smul_left, heatDivFree_inner h3 hτ, bilinForm,
    trilinear_sum h2 h3 hφ v]

end Breakdown.Freq

/-! ### Lemmas shared by several modules -/

namespace Breakdown.Freq

open MeasureTheory Set Real in
open scoped ENNReal ContDiff in
/-- Assume `FieldOpRealized`, the almost everywhere formula for the operators `fieldOp E F`, and
`τ > 0`. For every `f` in `L²(ℝ³; ℂ³)`,
`fieldOp id (fun ξ => phiFactor τ ξ • ContinuousLinearMap.id ℝ Coef) f` is almost everywhere
`ξ ↦ phiFactor τ ξ • f ξ`. The multiplier is continuous and has norm at most `1 + 1 / τ`. -/
theorem phi_ae (h1 : FieldOpRealized) {τ : ℝ} (hτ : 0 < τ) (f : L2C) :
    (fieldOp id (fun ξ => phiFactor τ ξ • ContinuousLinearMap.id ℝ Coef) f : Breakdown.Space → Coef)
      =ᵐ[volume] fun ξ => phiFactor τ ξ • f ξ := by
  have hc : Continuous (fun ξ : Breakdown.Space => phiFactor τ ξ • ContinuousLinearMap.id ℝ Coef) := by
    unfold phiFactor; fun_prop
  have := fieldOp_id_ae h1 hc.aestronglyMeasurable
    (norm_phiFactor_smul_le hτ) f
  simpa using this

end Breakdown.Freq
