/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.R3.Pressure.Flux.Test
import NavierStokes.R3.Pressure.Flux.Localized.TensorBounds
import NavierStokes.R3.Pressure.Flux.Selected
import NavierStokes.R3.HeatKernel.Commutator
import CAS.CEGA

/-!
# Canonical pressure flux

The pressure difference is paired with compact smooth tests through the canonical
functional of `π* = ∑ RᵢRⱼ gᵢⱼ` from the proof of Lemma 10.5. Multiplying by the cutoff splits
each component into a Riesz transform of the localized tensor and a commutator, as in
(10.18). The first part is bounded by Hölder with exponents `6/5` and `6` and the weighted
Sobolev inequality (10.17); the commutator part by the kernel bound of
`Comparison.rieszCommutatorConstant`. Every integral in the split is shown to be integrable
before its norm is estimated, and the final bound is uniform in time and in the radius.

## Main definitions

* `canonicalCutoffFlux`: the canonical pressure flux of a slice of `w = u - v`.

## Main results

* `pressurePair_decomposition`: the splitting (10.18) of one pressure pairing.
* `cutoff_pressurePair_bound`: the bound of one canonical pressure component.
* `exists_uniform_pressure_flux_bound`: the pressure flux bound uniform in time and radius.

## Implementation notes

The paper bounds the first sum of (10.18) in `L^{3/2}` with the `L^p` boundedness of Riesz
transforms. We instead pair the localized tensor in `L^{6/5}` with `RᵢRⱼ` of the test in `L⁶`
(`riesz_rTest_bound`); `RieszTestOperators.lpNorm_six_rieszTest_le` bounds the latter by the
Sobolev inequality and the `L²` bound of `RᵢRⱼ`, so no `L^p` theory of singular integrals is
needed. The gradient of the test brings `A_R / R` into the bound, so
`WholeSpaceComparisonClosure.pressureEnvelope` differs in form from (10.19); after (10.17), every
power of `A_R` in it is still at most `3/2`.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Lemma 10.5: the splitting (10.18) and the flux bound (10.19).
-/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff ENNReal Topology BigOperators

namespace NavierStokesR3.PressureFlux

open ProblemStatement Comparison

/-- The `Lᵖ` norm is unchanged by the embedding `ℝ → ℂ`. -/
private theorem lpNorm_ofReal (p : ℝ≥0∞) (f : ℝ^3 → ℝ) :
    comparisonLpNorm p (fun x ↦ (f x : ℂ)) = comparisonLpNorm p f := by
  apply congrArg ENNReal.toReal
  by_cases hf : AEStronglyMeasurable f volume
  · exact eLpNorm_congr_norm_ae (Complex.ofRealCLM.continuous.comp_aestronglyMeasurable hf)
      hf (Eventually.of_forall fun x ↦ Complex.norm_real (f x))
  · have hcomplex : ¬ AEStronglyMeasurable (fun x ↦ (f x : ℂ)) volume := by
      intro h
      apply hf
      simpa using Complex.continuous_re.comp_aestronglyMeasurable h
    rw [eLpNorm_of_not_aestronglyMeasurable hcomplex, eLpNorm_of_not_aestronglyMeasurable hf]

/-- The `Lᵖ` norm of the derivative of a real test viewed in the complex Schwartz space. -/
private theorem lpNorm_fderiv_realTest (p : ℝ≥0∞) (f : ℝ^3 → ℝ)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    comparisonLpNorm p (fderiv ℝ (fun x ↦ PressureRecovery.realTest f hf hc x)) =
      comparisonLpNorm p (fderiv ℝ f) := by
  apply congrArg ENNReal.toReal
  apply eLpNorm_congr_norm_ae
    (((Complex.ofRealCLM.contDiff.comp hf).continuous_fderiv (by simp)).aestronglyMeasurable)
    ((hf.continuous_fderiv (by simp)).aestronglyMeasurable)
  refine Eventually.of_forall fun x ↦ ?_
  change ‖fderiv ℝ (Complex.ofRealCLM ∘ f) x‖ = _
  rw [(Complex.ofRealCLM.hasFDerivAt.comp x
    ((contDiff_infty.1 hf 1).differentiable (by simp) x).hasFDerivAt).fderiv]
  exact Complex.ofRealLI.norm_toContinuousLinearMap_comp

/-- The cutoff `φ_R` is Lipschitz with constant `C₁/R`. -/
private theorem cutoff_lipschitz {R : ℝ} (hR : 0 < R) (x y : ℝ^3) :
    |ComparisonCutoffs.cutoff R x - ComparisonCutoffs.cutoff R y| ≤
      (ComparisonCutoffs.derivativeConstant 1 / R) * ‖x - y‖ :=
  convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ (contDiff_infty.1 (ComparisonCutoffs.cutoff_smooth R) 1).differentiable
      (by simp) z)
    (fun z _ ↦ ComparisonCutoffs.cutoff_fderiv_le hR z) (mem_univ y) (mem_univ x)

/-- The Hölder triple `5/6 + 1/6 = 1`. -/
private instance holder_six_fifths_six :
    ENNReal.HolderTriple (6 / 5) 6 1 := ⟨by
  have hz : (6 / 5 : ℝ≥0∞) ≠ 0 :=
    (ENNReal.toReal_pos_iff.mp (by norm_num : 0 < (6 / 5 : ℝ≥0∞).toReal)).1.ne'
  have hn := ENNReal.inv_ne_top.mpr hz
  apply (ENNReal.toReal_eq_toReal_iff' (ENNReal.add_ne_top.mpr ⟨hn, by norm_num⟩)
    (by norm_num)).mp
  rw [ENNReal.toReal_add hn (by norm_num)]
  norm_num⟩

/-- Hölder's inequality with exponents `6/5` and `6`. -/
private theorem norm_holder_pair_le {f : ℝ^3 → ℝ} {g : ℝ^3 → ℂ}
    (hf : MemLp f (6 / 5) volume) (hg : MemLp g 6 volume) :
    ‖∫ x, (f x : ℂ) * g x‖ ≤ comparisonLpNorm (6 / 5) f * comparisonLpNorm 6 g := by
  have hfc : MemLp (fun x ↦ (f x : ℂ)) (6 / 5) volume := hf.ofReal
  have he : eLpNorm (fun x ↦ (f x : ℂ) * g x) 1 volume ≤
      eLpNorm (fun x ↦ (f x : ℂ)) (6 / 5) volume * eLpNorm g 6 volume := by
    simpa using eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm
      (fun a b : ℂ ↦ a * b) 1 (by fun_prop)
      hfc.aestronglyMeasurable hg.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by simp)
  have ht := ENNReal.toReal_mono (ENNReal.mul_ne_top hfc.eLpNorm_ne_top hg.eLpNorm_ne_top) he
  change comparisonLpNorm 1 (fun x ↦ (f x : ℂ) * g x) ≤
    (eLpNorm (fun x ↦ (f x : ℂ)) (6 / 5) volume * eLpNorm g 6 volume).toReal at ht
  rw [ENNReal.toReal_mul] at ht
  change comparisonLpNorm 1 (fun x ↦ (f x : ℂ) * g x) ≤
    comparisonLpNorm (6 / 5) (fun x ↦ (f x : ℂ)) * comparisonLpNorm 6 g at ht
  rw [lpNorm_ofReal] at ht
  calc
    ‖∫ x, (f x : ℂ) * g x‖ ≤ ∫ x, ‖(f x : ℂ) * g x‖ := norm_integral_le_integral_norm _
    _ = comparisonLpNorm 1 (fun x ↦ (f x : ℂ) * g x) :=
      (MeasureTheory.lpNorm_one_eq_integral_norm
        (hf.ofReal.integrable_mul hg).aestronglyMeasurable).symm
    _ ≤ _ := ht

/-- The scalar test in the localized pressure flux. -/
noncomputable def fluxFunction (χ : ℝ^3 → ℝ) (w : ℝ^3 → ℝ^3) (x : ℝ^3) : ℝ :=
  fderiv ℝ χ x (w x)

/-- The flux test `Dχ[w]` is smooth. -/
private theorem fluxFunction_smooth {χ : ℝ^3 → ℝ} {w : ℝ^3 → ℝ^3}
    (hχ : ContDiff ℝ ∞ χ) (hw : ContDiff ℝ ∞ w) :
    ContDiff ℝ ∞ (fluxFunction χ w) :=
  (hχ.fderiv_right (m := ∞) (by simp)).clm_apply hw

/-- The flux test `Dχ[w]` inherits compact support from `χ`. -/
private theorem fluxFunction_compact {χ : ℝ^3 → ℝ} (hc : HasCompactSupport χ)
    (w : ℝ^3 → ℝ^3) : HasCompactSupport (fluxFunction χ w) :=
  (hc.fderiv ℝ).mono fun x hx hz ↦ hx (by simp [fluxFunction, hz])

/-- The compact Schwartz test used on the uncommuted side of the Riesz operator. -/
def rTest (R : ℝ) (hR : 0 < R) (w : ℝ^3 → ℝ^3) (hw : ContDiff ℝ ∞ w) :
    ComplexTest :=
  PressureRecovery.realTest (PressureFluxTest.cutoffTest R w)
    (PressureFluxTest.cutoffTest_smooth R hw) (PressureFluxTest.cutoffTest_hasCompactSupport hR w)

/-- The flux test `Dχ_R[w]`, represented in the Schwartz space. -/
def fluxTest (R : ℝ) (hR : 0 < R) (w : ℝ^3 → ℝ^3) (hw : ContDiff ℝ ∞ w) :
    ComplexTest :=
  PressureRecovery.realTest (fluxFunction (ComparisonCutoffs.weight R) w)
    (fluxFunction_smooth (ComparisonCutoffs.weight_smooth R) hw)
    (fluxFunction_compact (ComparisonCutoffs.weight_hasCompactSupport hR) w)

/-- Evaluation of `rTest`. -/
@[simp] private theorem rTest_apply (R : ℝ) (hR : 0 < R) (w : ℝ^3 → ℝ^3)
    (hw : ContDiff ℝ ∞ w) (x : ℝ^3) :
    rTest R hR w hw x = (PressureFluxTest.cutoffTest R w x : ℂ) := rfl

/-- Evaluation of `fluxTest`. -/
@[simp] private theorem fluxTest_apply (R : ℝ) (hR : 0 < R) (w : ℝ^3 → ℝ^3)
    (hw : ContDiff ℝ ∞ w) (x : ℝ^3) :
    fluxTest R hR w hw x = (fderiv ℝ (ComparisonCutoffs.weight R) x (w x) : ℂ) := rfl

/-- The flux test factors as `φ_R² r_R`. -/
private theorem fluxTest_eq_multiplier_rTest (R : ℝ) (hR : 0 < R) (w : ℝ^3 → ℝ^3)
    (hw : ContDiff ℝ ∞ w) (x : ℝ^3) :
    fluxTest R hR w hw x = ComparisonCutoffs.cutoff R x ^ 2 • rTest R hR w hw x := by
  rw [fluxTest_apply, rTest_apply, ← PressureFluxTest.cutoffTest_flux_identity]
  simp [ComparisonCutoffs.multiplier, Complex.real_smul]

/-- The commutator integral in the heat-kernel estimate. -/
def commutatorPair (i j : Fin 3) (h g : ℝ^3 → ℝ) (ψ ψh : ComplexTest) : ℂ :=
  ∫ x, g x • (rieszTest i j ψh x - h x • rieszTest i j ψ x)

/-- The splitting (10.18) of one pressure pairing into a Riesz transform of the localized
tensor and a commutator integral. -/
private theorem pressurePair_decomposition (i j : Fin 3) {h g : ℝ^3 → ℝ}
    (hg : Integrable g volume) (hhg : MemLp (fun x ↦ h x * g x) (6 / 5) volume)
    (ψ ψh : ComplexTest) :
    pressurePair i j g ψh =
      (∫ x, (h x * g x : ℝ) * rieszTest i j ψ x) + commutatorPair i j h g ψ ψh := by
  have hgc : Integrable (fun x ↦ (g x : ℂ)) volume := by
    simpa only [Complex.ofRealCLM_apply] using Complex.ofRealCLM.integrable_comp hg
  have hq := RieszTestOperators.integrable_mul_rieszTest i j ψh hgc
  have hl : Integrable (fun x ↦ ((h x * g x : ℝ) : ℂ) * rieszTest i j ψ x) volume :=
    hhg.ofReal.integrable_mul (RieszTestOperators.memLp_rieszTest_six i j ψ)
  have he : commutatorPair i j h g ψ ψh = pressurePair i j g ψh -
      (∫ x, (h x * g x : ℝ) * rieszTest i j ψ x) := by
    rw [commutatorPair, pressurePair, ← integral_sub hq hl]
    apply integral_congr_ae
    exact Eventually.of_forall fun x ↦ by cas
  simpa only [add_comm] using (eq_sub_iff_add_eq.mp he).symm

/-- The fixed constant in the Riesz-test Sobolev inequality. -/
def rieszSobolevConstant : ℝ := 3 * WeightedSobolev.sobolevConstant

/-- The Riesz-Sobolev constant is nonnegative. -/
private theorem rieszSobolevConstant_nonneg : 0 ≤ rieszSobolevConstant :=
  mul_nonneg (by norm_num) WeightedSobolev.sobolevConstant_nonneg

/-- The constant in the bound of the localized Riesz part. -/
def localPairConstant : ℝ := rieszSobolevConstant * PressureFluxTest.cutoffDerivativeConstant

/-- The localized pair constant is nonnegative. -/
private theorem localPairConstant_nonneg : 0 ≤ localPairConstant :=
  mul_nonneg rieszSobolevConstant_nonneg PressureFluxTest.cutoffDerivativeConstant_pos.le

/-- The `L⁶` norm of a Riesz transform of `rTest`, by Sobolev and the derivative bound of the
test. -/
private theorem riesz_rTest_bound {R : ℝ} (hR : 0 < R) {w : ℝ^3 → ℝ^3}
    (hw : ContDiff ℝ ∞ w) (hw2 : MemLp w 2 volume) (i j : Fin 3) :
    comparisonLpNorm 6 (rieszTest i j (rTest R hR w hw)) ≤ localPairConstant *
      (Real.sqrt (∫ x, ComparisonCutoffs.cutoff R x ^ 8 * gradientSq w x) / R +
        comparisonLpNorm 2 w / R ^ 2) := by
  calc
    _ ≤ rieszSobolevConstant * comparisonLpNorm 2 (fderiv ℝ (fun x ↦ rTest R hR w hw x)) := by
      simpa only [rieszSobolevConstant, WeightedSobolev.sobolevConstant] using
        RieszTestOperators.lpNorm_six_rieszTest_le i j (rTest R hR w hw)
    _ = rieszSobolevConstant * comparisonLpNorm 2 (fderiv ℝ (PressureFluxTest.cutoffTest R w)) :=
      congrArg (rieszSobolevConstant * ·) (lpNorm_fderiv_realTest _ _ _ _)
    _ ≤ rieszSobolevConstant * ((PressureFluxTest.cutoffDerivativeConstant / R) *
        Real.sqrt (∫ x, ComparisonCutoffs.cutoff R x ^ 8 * gradientSq w x) +
          (PressureFluxTest.cutoffDerivativeConstant / R ^ 2) * comparisonLpNorm 2 w) :=
      mul_le_mul_of_nonneg_left (PressureFluxTest.cutoffTest_derivative_bound hR hw hw2).2
        rieszSobolevConstant_nonneg
    _ = _ := by unfold localPairConstant; ring

/-- The fixed coefficient after combining the commutator and test-function bounds. -/
def commutatorConstant : ℝ :=
  (Comparison.rieszCommutatorConstant * max (2 * ComparisonCutoffs.derivativeConstant 1) 1) *
    (8 * ComparisonCutoffs.derivativeConstant 1)

/-- The commutator constant is nonnegative. -/
private theorem commutatorConstant_nonneg : 0 ≤ commutatorConstant := by
  have := Comparison.rieszCommutatorConstant_pos
  have := ComparisonCutoffs.derivativeConstant_pos 1
  unfold commutatorConstant
  positivity

/-- The commutator part of one pairing is at most
`C ‖g‖₁ ‖w‖₂^{1/4} R^{-7/4} ‖φ_R⁴ w‖₆^{3/4}`, from the `L^{4/3}` kernel bound, Young's
inequality and the `L⁴` interpolation bound of `rTest`. -/
private theorem cutoff_commutator_bound {R : ℝ} (hR : 0 < R) {w : ℝ^3 → ℝ^3}
    (hw : ContDiff ℝ ∞ w) (hw2 : MemLp w 2 volume) {g : ℝ^3 → ℝ}
    (hg : Integrable g volume) (i j : Fin 3) :
    ‖commutatorPair i j (ComparisonCutoffs.multiplier R) g
      (rTest R hR w hw) (fluxTest R hR w hw)‖ ≤
      commutatorConstant * comparisonLpNorm 1 g * comparisonLpNorm 2 w ^ (1 / 4 : ℝ) *
        R ^ (-(7 / 4 : ℝ)) *
          comparisonLpNorm 6 (fun x ↦ ComparisonCutoffs.cutoff R x ^ 4 • w x) ^ (3 / 4 : ℝ) := by
  have h := Comparison.riesz_commutator_pair_bound i j hR
    (ComparisonCutoffs.cutoff_smooth R).continuous.measurable
    (ComparisonCutoffs.cutoff_mem_Icc R) (cutoff_lipschitz hR) hg
    (rTest R hR w hw) (fluxTest R hR w hw)
    (fluxTest_eq_multiplier_rTest R hR w hw) ((rTest R hR w hw).memLp 4 (by norm_num))
  have h4 := (PressureFluxTest.cutoffTest_four_bound hR hw hw2).2
  rw [← lpNorm_ofReal] at h4
  have := Comparison.rieszCommutatorConstant_pos
  have := ComparisonCutoffs.derivativeConstant_pos 1
  have hG : 0 ≤ comparisonLpNorm 1 g := MeasureTheory.lpNorm_nonneg
  have hR7 : R ^ (-(3 / 4 : ℝ)) / R = R ^ (-(7 / 4 : ℝ)) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one R, ← Real.rpow_add hR]
    norm_num
  calc
    _ ≤ _ := h
    _ ≤ (Comparison.rieszCommutatorConstant * max (2 * ComparisonCutoffs.derivativeConstant 1) 1) *
        R ^ (-(3 / 4 : ℝ)) * comparisonLpNorm 1 g *
          ((8 * ComparisonCutoffs.derivativeConstant 1 / R) * comparisonLpNorm 2 w ^ (1 / 4 : ℝ) *
            comparisonLpNorm 6 (fun x ↦ ComparisonCutoffs.cutoff R x ^ 4 • w x) ^
              (3 / 4 : ℝ)) := by
      gcongr
      exact h4
    _ = _ := by
      rw [← hR7, commutatorConstant]
      ring

/-- One canonical pressure component: the splitting (10.18), Hölder with exponents `6/5` and
`6` and the Riesz-Sobolev bound for the local part, and `cutoff_commutator_bound` for the
commutator. -/
private theorem cutoff_pressurePair_bound {R : ℝ} (hR : 0 < R) {u v : VelocityField} {t : ℝ}
    (hu : ContDiff ℝ ∞ (fun x ↦ u (t, x))) (hv : ContDiff ℝ ∞ (fun x ↦ v (t, x)))
    (hw2 : MemLp (fun x ↦ (u - v) (t, x)) 2 volume)
    (hu3 : MemLp (fun x ↦ u (t, x)) 3 volume) (i j : Fin 3)
    (hg : Integrable (tensorDiff u v t i j) volume) :
    ‖pressurePair i j (tensorDiff u v t i j)
      (fluxTest R hR (fun x ↦ (u - v) (t, x)) (hu.sub hv))‖ ≤
      localPairConstant *
        (comparisonLpNorm 2 (fun x ↦ (u - v) (t, x)) ^ (3 / 2 : ℝ) *
            cutoffL6 (ComparisonCutoffs.cutoff R) (u - v) t ^ (1 / 2 : ℝ) +
          2 * comparisonLpNorm 2 (fun x ↦ (u - v) (t, x)) *
            comparisonLpNorm 3 (fun x ↦ u (t, x))) *
        (dissipationRoot (ComparisonCutoffs.cutoff R) (u - v) t / R +
          comparisonLpNorm 2 (fun x ↦ (u - v) (t, x)) / R ^ 2) +
      commutatorConstant * comparisonLpNorm 1 (tensorDiff u v t i j) *
        comparisonLpNorm 2 (fun x ↦ (u - v) (t, x)) ^ (1 / 4 : ℝ) * R ^ (-(7 / 4 : ℝ)) *
          cutoffL6 (ComparisonCutoffs.cutoff R) (u - v) t ^ (3 / 4 : ℝ) := by
  have ht := LocalizedTensorBounds.weighted_tensorDiff_bound
    (ComparisonCutoffs.cutoff_smooth R).continuous
    (ComparisonCutoffs.cutoff_hasCompactSupport hR) hu.continuous hv.continuous hw2 hu3
    (ComparisonCutoffs.cutoff_nonneg R) (ComparisonCutoffs.cutoff_le_one R) i j
  have hr := RieszTestOperators.memLp_rieszTest_six i j
    (rTest R hR (fun x ↦ (u - v) (t, x)) (hu.sub hv))
  rw [pressurePair_decomposition i j hg ht.1]
  refine (norm_add_le _ _).trans (add_le_add ?_ (cutoff_commutator_bound hR (hu.sub hv) hw2 hg i j))
  calc
    _ ≤ _ := norm_holder_pair_le ht.1 hr
    _ ≤ (comparisonLpNorm 2 (fun x ↦ (u - v) (t, x)) ^ (3 / 2 : ℝ) *
            cutoffL6 (ComparisonCutoffs.cutoff R) (u - v) t ^ (1 / 2 : ℝ) +
          2 * comparisonLpNorm 2 (fun x ↦ (u - v) (t, x)) *
            comparisonLpNorm 3 (fun x ↦ u (t, x))) *
        (localPairConstant * (dissipationRoot (ComparisonCutoffs.cutoff R) (u - v) t / R +
          comparisonLpNorm 2 (fun x ↦ (u - v) (t, x)) / R ^ 2)) :=
      mul_le_mul ht.2 (riesz_rTest_bound hR (hu.sub hv) hw2 i j) MeasureTheory.lpNorm_nonneg
        (by
          have : 0 ≤ comparisonLpNorm 2 (fun x ↦ (u - v) (t, x)) := MeasureTheory.lpNorm_nonneg
          have : 0 ≤ comparisonLpNorm 3 (fun x ↦ u (t, x)) := MeasureTheory.lpNorm_nonneg
          have : 0 ≤ cutoffL6 (ComparisonCutoffs.cutoff R) (u - v) t := MeasureTheory.lpNorm_nonneg
          positivity)
    _ = _ := by ring

/-- The coefficient after fixing uniform bounds for the three data norms. -/
def uniformCoefficient (C₁ C₂ M₀ U₀ G₀ : ℝ) : ℝ :=
  C₁ * (M₀ ^ (3 / 2 : ℝ) + 2 * M₀ * U₀) * (M₀ + 1) +
    C₂ * G₀ * M₀ ^ (1 / 4 : ℝ)

/-- Collecting constants uses only the fixed data-norm bounds, not the radius. -/
private theorem uniform_expression_bound {C₁ C₂ M₀ U₀ G₀ M U G A B R : ℝ}
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hM : 0 ≤ M) (hU : 0 ≤ U) (hG : 0 ≤ G) (hA : 0 ≤ A)
    (hB : 0 ≤ B) (hMM : M ≤ M₀) (hUU : U ≤ U₀) (hGG : G ≤ G₀) (hR : 0 < R) :
    C₁ * (M ^ (3 / 2 : ℝ) * B ^ (1 / 2 : ℝ) + 2 * M * U) *
        (A / R + M / R ^ 2) +
      C₂ * G * M ^ (1 / 4 : ℝ) * R ^ (-(7 / 4 : ℝ)) * B ^ (3 / 4 : ℝ) ≤
    uniformCoefficient C₁ C₂ M₀ U₀ G₀ *
      ((B ^ (1 / 2 : ℝ) + 1) * (A / R + 1 / R ^ 2) +
        R ^ (-(7 / 4 : ℝ)) * B ^ (3 / 4 : ℝ)) := by
  have hM₀ := hM.trans hMM
  have hU₀ := hU.trans hUU
  have hG₀ := hG.trans hGG
  have hB₁ := Real.rpow_nonneg hB (1 / 2 : ℝ)
  have hAR : 0 ≤ A / R := div_nonneg hA hR.le
  have hInv : 0 ≤ 1 / R ^ 2 := by positivity
  have hT : M ^ (3 / 2 : ℝ) * B ^ (1 / 2 : ℝ) + 2 * M * U ≤
      (M₀ ^ (3 / 2 : ℝ) + 2 * M₀ * U₀) * (B ^ (1 / 2 : ℝ) + 1) := by
    have hM₀p := Real.rpow_nonneg hM₀ (3 / 2 : ℝ)
    calc
      _ ≤ M₀ ^ (3 / 2 : ℝ) * B ^ (1 / 2 : ℝ) + 2 * M₀ * U₀ := by gcongr
      _ ≤ _ := by nlinarith only [hM₀p, mul_nonneg (mul_nonneg hM₀ hU₀) hB₁]
  have hD : A / R + M / R ^ 2 ≤ (M₀ + 1) * (A / R + 1 / R ^ 2) := by
    have : M / R ^ 2 ≤ M₀ * (1 / R ^ 2) := by rw [mul_one_div]; gcongr
    nlinarith only [this, mul_nonneg hM₀ hAR, hInv]
  have hK₁ : 0 ≤ C₁ * (M₀ ^ (3 / 2 : ℝ) + 2 * M₀ * U₀) * (M₀ + 1) := by positivity
  have hK₂ : 0 ≤ C₂ * G₀ * M₀ ^ (1 / 4 : ℝ) := by positivity
  have hE₁ : 0 ≤ (B ^ (1 / 2 : ℝ) + 1) * (A / R + 1 / R ^ 2) := by positivity
  have hE₂ : 0 ≤ R ^ (-(7 / 4 : ℝ)) * B ^ (3 / 4 : ℝ) := by positivity
  calc
    _ ≤ C₁ * ((M₀ ^ (3 / 2 : ℝ) + 2 * M₀ * U₀) * (B ^ (1 / 2 : ℝ) + 1)) *
          ((M₀ + 1) * (A / R + 1 / R ^ 2)) +
        C₂ * G₀ * M₀ ^ (1 / 4 : ℝ) * R ^ (-(7 / 4 : ℝ)) * B ^ (3 / 4 : ℝ) := by
      gcongr
    _ ≤ _ := by
      unfold uniformCoefficient
      nlinarith only [mul_nonneg hK₁ hE₂, mul_nonneg hK₂ hE₁]

/-- The canonical pressure flux `∑ᵢⱼ ⟨RᵢRⱼ gᵢⱼ, Dχ_R[w]⟩` of a time slice of the difference
`w = u - v` of two velocities. -/
def canonicalCutoffFlux (R : ℝ) (hR : 0 < R) (u v : VelocityField) (t : ℝ)
    (hu : ContDiff ℝ ∞ (fun x ↦ u (t, x))) (hv : ContDiff ℝ ∞ (fun x ↦ v (t, x))) : ℂ :=
  ∑ i : Fin 3, ∑ j : Fin 3,
    pressurePair i j (tensorDiff u v t i j) (fluxTest R hR (fun x ↦ (u - v) (t, x)) (hu.sub hv))

/-- The canonical cutoff flux of a smooth slice obeying the norm bounds `M₀`, `U₀`, `G₀`, with a
coefficient that does not depend on the radius. -/
private theorem norm_canonicalCutoffFlux_le {M₀ U₀ G₀ R : ℝ} (hR : 0 < R) {u v : VelocityField}
    {t : ℝ} (hu : ContDiff ℝ ∞ (fun x ↦ u (t, x))) (hv : ContDiff ℝ ∞ (fun x ↦ v (t, x)))
    (hw2 : MemLp (fun x ↦ (u - v) (t, x)) 2 volume)
    (hu3 : MemLp (fun x ↦ u (t, x)) 3 volume)
    (hg : ∀ i j : Fin 3, Integrable (tensorDiff u v t i j) volume)
    (hM : comparisonLpNorm 2 (fun x ↦ (u - v) (t, x)) ≤ M₀)
    (hU : comparisonLpNorm 3 (fun x ↦ u (t, x)) ≤ U₀)
    (hG : ∀ i j : Fin 3, comparisonLpNorm 1 (tensorDiff u v t i j) ≤ G₀) :
    ‖canonicalCutoffFlux R hR u v t hu hv‖ ≤
      9 * uniformCoefficient localPairConstant commutatorConstant M₀ U₀ G₀ *
        ((cutoffL6 (ComparisonCutoffs.cutoff R) (u - v) t ^ (1 / 2 : ℝ) + 1) *
          (dissipationRoot (ComparisonCutoffs.cutoff R) (u - v) t / R + 1 / R ^ 2) +
          R ^ (-(7 / 4 : ℝ)) * cutoffL6 (ComparisonCutoffs.cutoff R) (u - v) t ^ (3 / 4 : ℝ)) := by
  calc
    _ ≤ ∑ i : Fin 3, ∑ j : Fin 3, ‖pressurePair i j (tensorDiff u v t i j)
        (fluxTest R hR (fun x ↦ (u - v) (t, x)) (hu.sub hv))‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ norm_sum_le _ _)
    _ ≤ ∑ _i : Fin 3, ∑ _j : Fin 3, uniformCoefficient localPairConstant commutatorConstant
        M₀ U₀ G₀ * ((cutoffL6 (ComparisonCutoffs.cutoff R) (u - v) t ^ (1 / 2 : ℝ) + 1) *
          (dissipationRoot (ComparisonCutoffs.cutoff R) (u - v) t / R + 1 / R ^ 2) +
          R ^ (-(7 / 4 : ℝ)) * cutoffL6 (ComparisonCutoffs.cutoff R) (u - v) t ^ (3 / 4 : ℝ)) := by
      gcongr with i _ j _
      exact (cutoff_pressurePair_bound hR hu hv hw2 hu3 i j (hg i j)).trans
        (uniform_expression_bound localPairConstant_nonneg commutatorConstant_nonneg
          MeasureTheory.lpNorm_nonneg MeasureTheory.lpNorm_nonneg MeasureTheory.lpNorm_nonneg
          (Real.sqrt_nonneg _) MeasureTheory.lpNorm_nonneg hM hU (hG i j) hR)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- The physical pressure flux has a single bound uniform in time and cutoff radius.
All hypotheses on the pressure are exactly those already present in pressure recovery. -/
theorem exists_uniform_pressure_flux_bound {T : ℝ} {u v : VelocityField}
    {p q : PressureField} (H : PressureRecovery.Hypotheses T u v p q)
    (M₀ U₀ G₀ : ℝ) (hM₀ : 0 ≤ M₀) (hU₀ : 0 ≤ U₀) (hG₀ : 0 ≤ G₀)
    (hM : ∀ t ∈ Icc 0 T, MemLp (fun x ↦ (u - v) (t, x)) 2 volume ∧
      comparisonLpNorm 2 (fun x ↦ (u - v) (t, x)) ≤ M₀)
    (hU : ∀ t ∈ Icc 0 T, MemLp (fun x ↦ u (t, x)) 3 volume ∧
      comparisonLpNorm 3 (fun x ↦ u (t, x)) ≤ U₀)
    (hG : ∀ t ∈ Icc 0 T, ∀ i j : Fin 3,
      Integrable (tensorDiff u v t i j) volume ∧ comparisonLpNorm 1 (tensorDiff u v t i j) ≤ G₀) :
    ∃ CP : ℝ, 0 ≤ CP ∧ ∀ R : ℝ, 1 ≤ R → ∀ t ∈ Ioo 0 T,
      |∫ x, (p - q) (t, x) * fderiv ℝ (ComparisonCutoffs.weight R) x ((u - v) (t, x))| ≤ CP *
        ((cutoffL6 (ComparisonCutoffs.cutoff R) (u - v) t ^ (1 / 2 : ℝ) + 1) *
          (dissipationRoot (ComparisonCutoffs.cutoff R) (u - v) t / R + 1 / R ^ 2) +
          R ^ (-(7 / 4 : ℝ)) * cutoffL6 (ComparisonCutoffs.cutoff R) (u - v) t ^ (3 / 4 : ℝ)) := by
  have := localPairConstant_nonneg
  have := commutatorConstant_nonneg
  refine ⟨9 * uniformCoefficient localPairConstant commutatorConstant M₀ U₀ G₀,
    by unfold uniformCoefficient; positivity, fun R hR t ht ↦ ?_⟩
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have ht' : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
  have hu := H.smooth_u.contDiff_prodMk_right ht'
  have hv := H.smooth_v.contDiff_prodMk_right ht'
  have hflux : (∫ x, (p - q) (t, x) * fderiv ℝ (ComparisonCutoffs.weight R) x ((u - v) (t, x))) =
      (canonicalCutoffFlux R hR0 u v t hu hv).re := by
    simpa only [canonicalCutoffFlux, fluxTest, fluxFunction] using!
      SelectedPressureFlux.pressure_flux_eq_canonical H ht
        (ComparisonCutoffs.weight_smooth R) (ComparisonCutoffs.weight_hasCompactSupport hR0)
  rw [hflux]
  exact (Complex.abs_re_le_norm _).trans (norm_canonicalCutoffFlux_le hR0 hu hv (hM t ht').1
    (hU t ht').1 (fun i j ↦ (hG t ht' i j).1) (hM t ht').2 (hU t ht').2
    fun i j ↦ (hG t ht' i j).2)

end NavierStokesR3.PressureFlux
