/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.R3.H3.Energy.PressureDistribution
import NavierStokes.R3.H3.Energy.DivCurlFourier
import PDE.FDeriv.PartialDeriv.Transforms

/-!
# Pressure cancellation for ordinary first-order Sobolev fields

The pressure is any `C¹` scalar function with square-integrable gradient. Its pairing with a
divergence-free `H¹` field vanishes.

## Main results

* `pressure_pairing_zero`: a divergence-free `H¹` field is orthogonal to every
  square-integrable `C¹` pressure gradient.
-/

noncomputable section

open Set Filter MeasureTheory LineDeriv
open scoped ContDiff Topology BigOperators LineDeriv

namespace NavierStokesR3.H3PressureOrthogonality

open NavierStokes.ProblemStatement
open H3Comparison H3PressureDistribution

/-- The `i`-th coordinate of `ℝ³` as a real-linear map into `ℂ`. -/
def complexComponent (i : Fin 3) : ℝ^3 →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (EuclideanSpace.proj i)

/-- Evaluation of `complexComponent`. -/
@[simp] theorem complexComponent_apply (i : Fin 3) (x : ℝ^3) :
    complexComponent i x = (x i : ℂ) := rfl

/-- A family of `L²` functions whose pointwise sum vanishes has zero distributional sum. -/
private theorem sum_distribution_eq_zero (f : Fin 3 → ℝ^3 → ℂ)
    (hf : ∀ i, MemLp (f i) 2 volume)
    (hzero : ∀ᵐ x : ℝ^3 ∂volume, ∑ i : Fin 3, f i x = 0) :
    (∑ i : Fin 3, distribution ((hf i).toLp (f i))) = 0 := by
  ext ψ
  change (∑ i : Fin 3, distribution ((hf i).toLp (f i)) ψ) = 0
  simp only [distribution, Lp.toTemperedDistribution_apply, smul_eq_mul]
  have hi (i : Fin 3) : Integrable (fun x : ℝ^3 ↦ ψ x * (hf i).toLp (f i) x) :=
    (ψ.memLp (p := 2) (μ := volume)).integrable_mul (Lp.memLp ((hf i).toLp (f i)))
  rw [← integral_finsetSum _ (fun i _ ↦ hi i)]
  apply integral_eq_zero_of_ae
  have hrep : ∀ᵐ x : ℝ^3 ∂volume, ∀ i : Fin 3, (hf i).toLp (f i) x = f i x := by
    rw [ae_all_iff]
    exact fun i ↦ (hf i).coeFn_toLp
  filter_upwards [hzero, hrep] with x hx hr
  simp only [hr, ← Finset.mul_sum, hx, mul_zero, Pi.zero_apply]

/-- A divergence-free ordinary H¹ field is orthogonal to an arbitrary C¹
pressure gradient in L². -/
theorem pressure_pairing_zero {w : ℝ^3 → ℝ^3} {dw : Fin 3 → ℝ^3 → ℝ^3}
    (hw : H1Approximation w dw)
    (hdiv : ∀ᵐ x : ℝ^3 ∂volume, ∑ i : Fin 3, dw i x i = 0)
    {p : ℝ^3 → ℝ} (hp : ContDiff ℝ 1 p)
    (hg : ∀ i : Fin 3, MemLp (∂[i] p) 2 volume) :
    (∫ x : ℝ^3, ∑ i : Fin 3, w x i * ∂[i] p x) = 0 := by
  let pC : ℝ^3 → ℂ := fun x ↦ (p x : ℂ)
  have hpC : ContDiff ℝ 1 pC := Complex.ofRealCLM.contDiff.comp hp
  have hgC : ∀ i : Fin 3, MemLp (∂[i] pC) 2 volume := by
    intro i
    rw [show pC = (fun x ↦ (p x : ℂ)) from rfl, PDE.partialDeriv_ofReal i p]
    exact Complex.ofRealCLM.comp_memLp' (hg i)
  let W : Fin 3 → Comparison.ComplexL2 := fun i ↦
    (hw.map (complexComponent i)).memLp.toLp (complexComponent i ∘ w)
  let G : Fin 3 → Comparison.ComplexL2 := fun i ↦
    (hgC i).toLp (∂[i] pC)
  have hd : (∑ i : Fin 3, LineDeriv.lineDerivOp (coordinateVector i)
      (Lp.toTemperedDistribution (W i))) = 0 := by
    change (∑ i : Fin 3, LineDeriv.lineDerivOp (coordinateVector i) (distribution
      ((hw.map (complexComponent i)).memLp.toLp (complexComponent i ∘ w)))) = 0
    have hd (i : Fin 3) := H3PressureDistribution.H1Approximation.derivative_distribution
      (hw.map (complexComponent i)) i
    simp_rw [hd]
    apply sum_distribution_eq_zero
    filter_upwards [hdiv] with x hx
    simpa only [Function.comp_apply, complexComponent_apply, ← Complex.ofReal_sum,
      Complex.ofReal_eq_zero] using hx
  have hc : ∀ i j : Fin 3, LineDeriv.lineDerivOp (coordinateVector i)
      (Lp.toTemperedDistribution (G j)) =
      LineDeriv.lineDerivOp (coordinateVector j) (Lp.toTemperedDistribution (G i)) :=
    gradient_curl_free hpC hgC
  have hz := H3DivCurlFourier.inner_eq_zero_of_divergence_eq_zero_curl_eq_zero W G hd hc
  have hi : (∫ x : ℝ^3, ∑ i : Fin 3,
      star ((complexComponent i ∘ w) x) * ∂[i] pC x) = 0 := by
    rw [← hz, H3DivCurlFourier.sum_inner_eq_integral]
    refine integral_congr_ae ?_
    have hrep : ∀ᵐ x : ℝ^3 ∂volume, ∀ i : Fin 3,
        W i x = (complexComponent i ∘ w) x ∧ G i x = ∂[i] pC x := by
      rw [ae_all_iff]
      exact fun i ↦ (hw.map (complexComponent i)).memLp.coeFn_toLp.and (hgC i).coeFn_toLp
    filter_upwards [hrep] with x hx
    exact Finset.sum_congr rfl fun i _ ↦ by rw [(hx i).1, (hx i).2]
  have hs (x : ℝ^3) : (∑ i : Fin 3, star ((complexComponent i ∘ w) x) *
      ∂[i] pC x) = ((∑ i : Fin 3, w x i * ∂[i] p x : ℝ) : ℂ) := by
    simp only [Function.comp_apply, complexComponent_apply, pC,
      PDE.partialDeriv_ofReal, Complex.star_def,
      Complex.conj_ofReal, Complex.ofReal_sum, Complex.ofReal_mul]
  simp_rw [hs] at hi
  rw [integral_complex_ofReal] at hi
  exact Complex.ofReal_eq_zero.mp hi

end NavierStokesR3.H3PressureOrthogonality
