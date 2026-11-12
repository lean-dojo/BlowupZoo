/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.R3.Pressure.Recovery.TemporalIdentity
import NavierStokes.R3.Fourier.TestDerivatives
import PDE.FDeriv.PartialDeriv.Transforms

/-!
# Compact tests used in pressure recovery

Real compact smooth tests are embedded in the complex Schwartz space.
The differential operators commute with this embedding. The pressure identities
pair the physical pressure only with compact spatial tests.

## Main definitions

* `realTest`: the complex Schwartz test of a real compact test.

## Main results

* `compact_harmonic_of_real`: harmonicity may be tested on real tests.
* `gradient_poisson_test`: the differentiated pressure Poisson equation on compact tests.
-/

noncomputable section

open PDE (laplacian)
open Set Filter MeasureTheory
open scoped Topology BigOperators ContDiff

namespace NavierStokesR3.PressureRecovery

open NavierStokes.ProblemStatement
open NavierStokes.PeriodicUniqueness
open Comparison (ComplexTest tensorDiff)
open ConservativeDifference HarmonicTestFunctionals PDE

/-- The canonical complex Schwartz test associated to a real compact test. -/
def realTest (ψ : ℝ^3 → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ) :
    ComplexTest :=
  (hcψ.comp_left (g := fun r : ℝ ↦ (r : ℂ)) (by simp)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hψ)

/-- Evaluation of `realTest`. -/
@[simp] theorem realTest_apply (ψ : ℝ^3 → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hcψ : HasCompactSupport ψ) (x : ℝ^3) : realTest ψ hψ hcψ x = (ψ x : ℂ) := rfl

/-- The Schwartz coordinate derivative of a real test is the real test of the derivative. -/
@[simp] theorem partialCLM_realTest (ψ : ℝ^3 → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hcψ : HasCompactSupport ψ) (i : Fin 3) :
    partialCLM i (realTest ψ hψ hcψ) =
      realTest (∂[i] ψ) (contDiff_top_partialDeriv hψ)
        (hcψ.partialDeriv i) := by
  ext x
  exact congrFun (PDE.partialDeriv_ofReal i ψ) x

/-- The Schwartz Laplacian of a real test is the real test of the Laplacian. -/
@[simp] theorem laplacianCLM_realTest (ψ : ℝ^3 → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hcψ : HasCompactSupport ψ) :
    laplacianCLM (realTest ψ hψ hcψ) =
      realTest (laplacian ψ) (hψ.coordinate_laplacian (by simp))
        hcψ.coordinate_laplacian := by
  ext x
  rw [laplacianCLM_apply, realTest_apply]
  simp only [laplacian, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  change ∂[i] ∂[i] (fun z ↦ (ψ z : ℂ)) x = _
  rw [PDE.partialDeriv_ofReal, PDE.partialDeriv_ofReal]

/-- Coordinate derivatives commute with the Laplacian on real tests. -/
theorem partial_laplacian_realTest (ψ : ℝ^3 → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hcψ : HasCompactSupport ψ) (k : Fin 3) :
    partialCLM k (laplacianCLM (realTest ψ hψ hcψ)) =
      laplacianCLM (partialCLM k (realTest ψ hψ hcψ)) := by
  rw [laplacianCLM_realTest ψ hψ hcψ,
    partialCLM_realTest (laplacian ψ) (hψ.coordinate_laplacian (by simp))
      hcψ.coordinate_laplacian k,
    partialCLM_realTest ψ hψ hcψ k,
    laplacianCLM_realTest (∂[k] ψ) (contDiff_top_partialDeriv hψ)
      (hcψ.partialDeriv k)]
  ext x
  exact congrArg Complex.ofReal (congrFun (PDE.partialDeriv_laplacian k (hψ.of_le (by simp))) x)

/-- Compact harmonicity of a complex linear functional can be verified using
real scalar tests alone. -/
theorem compact_harmonic_of_real (F : ComplexTest →ₗ[ℂ] ℂ)
    (hreal : ∀ (ψ : ℝ^3 → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ),
      F (laplacianCLM (realTest ψ hψ hcψ)) = 0) :
    ∀ ψ : ComplexTest, HasCompactSupport (ψ : ℝ^3 → ℂ) → F (laplacianCLM ψ) = 0 := by
  intro ψ hcψ
  -- Split `ψ` into its real and imaginary parts, two compact real tests.
  have hsplit : ψ = realTest (fun x ↦ (ψ x).re) (Complex.reCLM.contDiff.comp ψ.smooth')
      (hcψ.comp_left (g := Complex.re) (by simp)) +
      Complex.I • realTest (fun x ↦ (ψ x).im) (Complex.imCLM.contDiff.comp ψ.smooth')
        (hcψ.comp_left (g := Complex.im) (by simp)) := by
    ext x
    change ψ x = ((ψ x).re : ℂ) + Complex.I * ((ψ x).im : ℂ)
    apply Complex.ext <;> simp
  rw [hsplit]
  simp only [map_add, map_smul]
  rw [hreal (fun x ↦ (ψ x).re) (Complex.reCLM.contDiff.comp ψ.smooth')
      (hcψ.comp_left (g := Complex.re) (by simp)),
    hreal (fun x ↦ (ψ x).im) (Complex.imCLM.contDiff.comp ψ.smooth')
      (hcψ.comp_left (g := Complex.im) (by simp))]
  simp only [smul_zero, add_zero]

/-- The differentiated pressure Poisson equation tested against compact smooth functions:
`∫ ∂ₖπ Δψ = ∑ᵢⱼ ∫ Tᵢⱼ ∂ᵢ∂ⱼ∂ₖψ`. -/
theorem gradient_poisson_test {T t : ℝ} {u v : VelocityField}
    {p q : PressureField} {ψ : ℝ^3 → ℝ}
    (hu : ContDiffOn ℝ ∞ u (Comparison.slab 0 T))
    (hv : ContDiffOn ℝ ∞ v (Comparison.slab 0 T))
    (hp : ContDiffOn ℝ ∞ p (Comparison.slab 0 T))
    (hq : ContDiffOn ℝ ∞ q (Comparison.slab 0 T))
    (ht : t ∈ Ioo 0 T)
    (hdivu : ∀ s ∈ Ioo 0 T, ∀ x, spatialDivergence u s x = 0)
    (hdivv : ∀ s ∈ Ioo 0 T, ∀ x, spatialDivergence v s x = 0)
    (hNS : ∀ x, navierStokesResidual u p t x = navierStokesResidual v q t x)
    (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ) (k : Fin 3) :
    (∫ x, ∂[k] (fun y ↦ (p - q) (t, y)) x * laplacian ψ x) = ∑ i : Fin 3, ∑ j : Fin 3,
        ∫ x, tensorDiff u v t i j x *
          ∂[i] ∂[j] ∂[k] ψ x := by
  have hπ : ContDiff ℝ ∞ (fun y ↦ (p - q) (t, y)) :=
    (hp.contDiff_prodMk_right (Ioo_subset_Icc_self ht)).sub
      (hq.contDiff_prodMk_right (Ioo_subset_Icc_self ht))
  have hibp : (∫ x, ∂[k] (fun y ↦ (p - q) (t, y)) x * laplacian ψ x) =
      -(∫ x, (p - q) (t, x) * ∂[k] (laplacian ψ) x) := by
    simpa only [mul_comm] using PDE.Analysis.integral_mul_partialDeriv_eq_neg k
      (hψ.coordinate_laplacian (by simp)) (hπ.of_le (by simp)) hcψ.coordinate_laplacian
  have hpoisson := weak_pressure_poisson (ψ := ∂[k] ψ) hu hv hp hq ht hdivu hdivv hNS
    (contDiff_top_partialDeriv hψ) (hcψ.partialDeriv k)
  calc
    _ = -(∫ x, (p - q) (t, x) * ∂[k] (laplacian ψ) x) := hibp
    _ = -(∫ x, (p - q) (t, x) * laplacian (∂[k] ψ) x) := by
      rw [PDE.partialDeriv_laplacian k (hψ.of_le (by simp))]
    _ = ∑ i : Fin 3, ∑ j : Fin 3,
        ∫ x, tensorDiff u v t i j x *
          ∂[j] ∂[i] ∂[k] ψ x := by linarith
    _ = _ := Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      integral_congr_ae (Eventually.of_forall fun x ↦ by
        simp only [partialDeriv_partialDeriv_comm j i
          ((contDiff_top_partialDeriv hψ).of_le (by simp)) x])

/-- The pairing of the pressure-difference gradient with a compact test is continuous at
interior times: the spatial derivative of the smooth `p - q` is jointly continuous on the open slab,
and the test has compact support. -/
theorem pressure_gradient_pairing_continuousOn {T : ℝ} {p q : PressureField} {ψ : ℝ^3 → ℝ}
    (hp : ContDiffOn ℝ ∞ p (Comparison.slab 0 T))
    (hq : ContDiffOn ℝ ∞ q (Comparison.slab 0 T))
    (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ) (k : Fin 3) :
    ContinuousOn (fun t ↦ ∫ x, ∂[k] (fun y ↦ (p - q) (t, y)) x * ψ x)
      (Ioo 0 T) := by
  have hU : IsOpen (Ioo (0 : ℝ) T ×ˢ (univ : Set ℝ^3)) := isOpen_Ioo.prod isOpen_univ
  have hP : ContDiffOn ℝ 1 (p - q) (Ioo 0 T ×ˢ univ) :=
    ((hp.sub hq).of_le (by simp)).mono (prod_mono Ioo_subset_Icc_self le_rfl)
  have hD : ContinuousOn (fun z : ℝ × ℝ^3 ↦ fderiv ℝ (p - q) z (0, EuclideanSpace.single k 1))
      (Ioo 0 T ×ˢ univ) :=
    (hP.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const
  have heq : ∀ z ∈ Ioo 0 T ×ˢ (univ : Set ℝ^3),
      ∂[k] (fun y ↦ (p - q) (z.1, y)) z.2 * ψ z.2 =
        fderiv ℝ (p - q) z (0, EuclideanSpace.single k 1) * ψ z.2 := by
    intro z hz
    have hd : HasFDerivAt (p - q) (fderiv ℝ (p - q) (z.1, z.2)) (z.1, z.2) :=
      ((hP.differentiableOn one_ne_zero) z hz).differentiableAt (hU.mem_nhds hz) |>.hasFDerivAt
    have hc := hd.comp z.2 (hasFDerivAt_prodMk_right z.1 z.2)
    simp only [PDE.partialDeriv]
    rw [show (fun y ↦ (p - q) (z.1, y)) = (p - q) ∘ Prod.mk z.1 from rfl, hc.fderiv]
    simp
  apply CompactTimeIntegral.continuousOn_integral hcψ.isCompact
    ((hD.mul (hψ.continuous.comp continuous_snd).continuousOn).congr heq)
  intro t _ x hx
  simp [image_eq_zero_of_notMem_tsupport hx]

end NavierStokesR3.PressureRecovery
