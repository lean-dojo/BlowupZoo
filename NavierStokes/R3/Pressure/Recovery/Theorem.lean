/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.R3.Pressure.Recovery.Tests.CompactTests
import NavierStokes.R3.Pressure.Recovery.Tests.Functionals
import NavierStokes.R3.Comparison.TimeAverages
import NavierStokes.R3.Integration.WeakTimeContinuity
import NavierStokes.R3.Integration.TemporalTestUniqueness
import NavierStokes.R3.Fourier.HarmonicTestFunctionals
import NavierStokes.R3.Riesz.TestOperators

/-!
# Pressure recovery for smooth finite-energy comparisons

This is the pressure gradient step in the proof of Lemma 10.5: for two smooth solutions
with the same force and bounded energy, `∇(p - q) = ∇π*` with `π* = ∑ RᵢRⱼ gᵢⱼ` (10.16),
with no growth condition on the pressures (`gradient_recovery`). The physical pressure is
tested only against compact smooth functions. Averaging the conservative equation against
a time test `a ∈ C_c^∞(0, T)` gives a functional that is harmonic and bounded by the
Fourier `H³` norm, and such a functional vanishes.

## Main definitions

* `Hypotheses`: the hypotheses of the comparison argument.
* `velocityAverage`, `tensorAverage`: the time averages of the velocity and tensor.

## Main results

* `averaged_value_zero`: the averaged functional vanishes.
* `gradient_recovery`: the pressure gradient identification at every interior time.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Lemma 10.5: `∇π = ∇π*` with `π*` from (10.16).
-/

noncomputable section

open PDE (laplacian)
open Set Filter MeasureTheory
open scoped Topology BigOperators ContDiff

namespace NavierStokesR3.PressureRecovery

open NavierStokes.ProblemStatement
open NavierStokes.PeriodicUniqueness
open Comparison ConservativeDifference HarmonicTestFunctionals PressureFunctionals PDE

/-- The local smooth equation and uniform finite-energy
hypotheses of the comparison argument. -/
structure Hypotheses (T : ℝ) (u v : VelocityField) (p q : PressureField) : Prop where
  /-- The comparison time is positive. -/
  positive : 0 < T
  /-- The first velocity is smooth on the closed comparison slab. -/
  smooth_u : ContDiffOn ℝ ∞ u (Comparison.slab 0 T)
  /-- The second velocity is smooth on the closed comparison slab. -/
  smooth_v : ContDiffOn ℝ ∞ v (Comparison.slab 0 T)
  /-- The first pressure is smooth on the closed comparison slab. -/
  smooth_p : ContDiffOn ℝ ∞ p (Comparison.slab 0 T)
  /-- The second pressure is smooth on the closed comparison slab. -/
  smooth_q : ContDiffOn ℝ ∞ q (Comparison.slab 0 T)
  /-- The first velocity is divergence-free for `0 < t < T`. -/
  div_u : ∀ t ∈ Ioo 0 T, ∀ x, spatialDivergence u t x = 0
  /-- The second velocity is divergence-free for `0 < t < T`. -/
  div_v : ∀ t ∈ Ioo 0 T, ∀ x, spatialDivergence v t x = 0
  /-- The two Navier–Stokes residuals agree pointwise for `0 < t < T`. -/
  equation : ∀ t ∈ Ioo 0 T, ∀ x,
    navierStokesResidual u p t x = navierStokesResidual v q t x
  /-- The first velocity has uniformly bounded finite energy on `[0, T]`. -/
  energy_u : NavierStokesR3.ProblemStatement.UniformFiniteEnergy (Icc 0 T) u
  /-- The second velocity has uniformly bounded finite energy on `[0, T]`. -/
  energy_v : NavierStokesR3.ProblemStatement.UniformFiniteEnergy (Icc 0 T) v

/-- The time average `∫ a(t) (u - v)ₖ(t) dt` of one velocity component. -/
def velocityAverage (T : ℝ) (a : ℝ → ℝ) (u v : VelocityField) (k : Fin 3) : ℝ^3 → ℝ :=
  timeAverage T a (fun z ↦ (u - v) z k)

/-- The time average `∫ a(t) gᵢⱼ(t) dt` of one tensor component. -/
def tensorAverage (T : ℝ) (a : ℝ → ℝ) (u v : VelocityField)
    (i j : Fin 3) : ℝ^3 → ℝ :=
  timeAverage T a (fun z ↦ tensorDiff u v z.1 i j z.2)

/-- The tensor difference is integrable at each time, with an `L¹` bound uniform on `[0, T]`. -/
theorem Hypotheses.tensor_bound {T : ℝ} {u v : VelocityField} {p q : PressureField}
    (H : Hypotheses T u v p q) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc 0 T, ∀ i j : Fin 3,
      Integrable (tensorDiff u v t i j) ∧ (∫ x, ‖tensorDiff u v t i j x‖) ≤ M :=
  uniformFiniteEnergy_tensorDiff_bound
    (fun _t ht ↦ (H.smooth_u.contDiff_prodMk_right ht).continuous.aestronglyMeasurable)
    (fun _t ht ↦ (H.smooth_v.contDiff_prodMk_right ht).continuous.aestronglyMeasurable)
    H.energy_u H.energy_v

/-- Pairing the velocity average with a compact test is the time average of the pairings. -/
private theorem velocityAverage_pairing {T : ℝ} {u v : VelocityField} {p q : PressureField}
    (H : Hypotheses T u v p q) {a : ℝ → ℝ} (ha : ContinuousOn a (Icc 0 T))
    {ψ : ℝ^3 → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ) (k : Fin 3) :
    (∫ x, velocityAverage T a u v k x * ψ x) =
      ∫ t in Icc 0 T, a t * (∫ x, (u - v) (t, x) k * ψ x) := by
  obtain ⟨M, _, hM⟩ := uniformFiniteEnergy_difference_component_l2Sq_bound
    H.smooth_u.continuousOn H.smooth_v.continuousOn H.energy_u H.energy_v k
  have hf : ContinuousOn (fun z ↦ (u - v) z k) (Comparison.slab 0 T) :=
    (EuclideanSpace.proj k : ℝ^3 →L[ℝ] ℝ).continuous.comp_continuousOn
      (H.smooth_u.continuousOn.sub H.smooth_v.continuousOn)
  have h := timeAverage_complex_pairing_of_memLp_two
    (f := fun z ↦ (u - v) z k) (ψ := (realTest ψ hψ hcψ : ℝ^3 → ℂ)) ha hf
    (fun t ht ↦ (hM t ht).1) (fun t ht ↦ (hM t ht).2)
    (realTest ψ hψ hcψ).continuous ((realTest ψ hψ hcψ).memLp 2 two_ne_zero)
  apply Complex.ofReal_injective
  simpa only [velocityAverage, realTest_apply, ← Complex.ofReal_mul, integral_complex_ofReal] using
    h

/-- Pairing the tensor average with a compact test is the time average of the pairings. -/
private theorem tensorAverage_pairing {T : ℝ} {u v : VelocityField} {p q : PressureField}
    (H : Hypotheses T u v p q) {a : ℝ → ℝ} (ha : ContinuousOn a (Icc 0 T))
    {ψ : ℝ^3 → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ) (i j : Fin 3) :
    (∫ x, tensorAverage T a u v i j x * ψ x) =
      ∫ t in Icc 0 T, a t * (∫ x, tensorDiff u v t i j x * ψ x) := by
  obtain ⟨M, _, hM⟩ := H.tensor_bound
  obtain ⟨C, hC⟩ := hcψ.exists_bound_of_continuous hψ.continuous
  have h := timeAverage_complex_pairing_of_bounded
    (f := fun z ↦ tensorDiff u v z.1 i j z.2)
    (ψ := (realTest ψ hψ hcψ : ℝ^3 → ℂ)) ha
    (continuousOn_tensorDiff_field H.smooth_u.continuousOn H.smooth_v.continuousOn i j)
    (fun t ht ↦ (hM t ht i j).1) (fun t ht ↦ (hM t ht i j).2)
    (realTest ψ hψ hcψ).continuous ⟨C, fun x ↦ by simpa using hC x⟩
  apply Complex.ofReal_injective
  simpa only [tensorAverage, realTest_apply, ← Complex.ofReal_mul, integral_complex_ofReal] using h

/-- The averaged pressure difference functional on a real compact test. Averaging the
conservative equation in time turns the velocity, time derivative and tensor terms into the
averaged pressure gradient pairing. -/
private theorem averaged_value_realTest {T : ℝ} {u v : VelocityField} {p q : PressureField}
    (H : Hypotheses T u v p q) {a : ℝ → ℝ}
    (ha : ContDiff ℝ ∞ a) (hsupp : tsupport a ⊆ Ioo 0 T)
    {ψ : ℝ^3 → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ) (k : Fin 3) :
    averagedPressureDifferenceValue (velocityAverage T a u v k)
      (velocityAverage T (deriv a) u v k) (tensorAverage T a u v) k (realTest ψ hψ hcψ) =
      ((∫ t in Icc 0 T, a t *
        (∫ x, ∂[k] (fun y ↦ (p - q) (t, y)) x * ψ x) : ℝ) : ℂ) +
      ∑ i : Fin 3, ∑ j : Fin 3,
        pressurePair i j (tensorAverage T a u v i j) (partialCLM k (realTest ψ hψ hcψ)) := by
  unfold averagedPressureDifferenceValue
  congr 1
  have hsum : (∑ i : Fin 3, ∫ x, tensorAverage T a u v k i x * ∂[i] ψ x) =
      ∫ t in Icc 0 T, a t * (∑ i : Fin 3, ∫ x, tensorDiff u v t k i x * ∂[i] ψ x) := by
    have hpair : (∑ i : Fin 3, ∫ x, tensorAverage T a u v k i x * ∂[i] ψ x) =
        ∑ i : Fin 3, ∫ t in Icc 0 T,
          a t * (∫ x, tensorDiff u v t k i x * ∂[i] ψ x) := by
      apply Finset.sum_congr rfl
      intro i _
      exact tensorAverage_pairing (ψ := ∂[i] ψ) H ha.continuous.continuousOn
        (contDiff_top_partialDeriv hψ) (hcψ.partialDeriv i) k i
    rw [hpair]
    simp only [Finset.mul_sum]
    exact (integral_finsetSum _ (fun i _ ↦
      (ha.continuous.continuousOn.mul
        (PressureTemporalIdentity.tensor_test_continuousOn H.smooth_u.continuousOn
          H.smooth_v.continuousOn (contDiff_top_partialDeriv hψ).continuous
            (hcψ.partialDeriv i) k i)).integrableOn_Icc)).symm
  have hreal : (∫ x, velocityAverage T a u v k x * laplacian ψ x) +
      (∫ x, velocityAverage T (deriv a) u v k x * ψ x) +
      (∑ i : Fin 3, ∫ x, tensorAverage T a u v k i x * ∂[i] ψ x) =
      ∫ t in Icc 0 T, a t *
        (∫ x, ∂[k] (fun y ↦ (p - q) (t, y)) x * ψ x) := by
    rw [velocityAverage_pairing H ha.continuous.continuousOn (hψ.coordinate_laplacian (by simp))
        hcψ.coordinate_laplacian k,
      velocityAverage_pairing H (ha.continuous_deriv (by simp)).continuousOn hψ hcψ k, hsum]
    exact (PressureTemporalIdentity.pressure_time_identity H.positive H.smooth_u H.smooth_v
      H.smooth_p H.smooth_q H.div_u H.div_v H.equation ha hsupp hψ hcψ k).symm
  simp only [laplacianCLM_realTest, partialCLM_realTest, realTest_apply,
    ← Complex.ofReal_mul, integral_complex_ofReal]
  simpa only [Complex.ofReal_add, Complex.ofReal_sum] using congrArg Complex.ofReal hreal

/-- Averaging the differentiated Poisson equation commutes with each compact tensor pairing;
all derivatives remain on the compact test. The statement is in complex form, with the
triple derivative of `ψ` written as `partialCLM i (partialCLM j (partialCLM k ψ))`. -/
private theorem averaged_gradient_poisson_complex {T : ℝ} {u v : VelocityField}
    {p q : PressureField} (H : Hypotheses T u v p q) {a : ℝ → ℝ}
    (ha : ContDiff ℝ ∞ a) (hsupp : tsupport a ⊆ Ioo 0 T)
    {ψ : ℝ^3 → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ) (k : Fin 3) :
    ((∫ t in Icc 0 T, a t *
      (∫ x, ∂[k] (fun y ↦ (p - q) (t, y)) x * laplacian ψ x) : ℝ) : ℂ) =
      ∑ i : Fin 3, ∑ j : Fin 3, ∫ x, (tensorAverage T a u v i j x : ℂ) *
        partialCLM i (partialCLM j (partialCLM k (realTest ψ hψ hcψ))) x := by
  have hD (i j : Fin 3) :
      ContDiff ℝ ∞ (∂[i] ∂[j] ∂[k] ψ) :=
    contDiff_top_partialDeriv (contDiff_top_partialDeriv (contDiff_top_partialDeriv hψ))
  have hC (i j : Fin 3) :
      HasCompactSupport (∂[i] ∂[j] ∂[k] ψ) :=
    ((hcψ.partialDeriv k).partialDeriv j).partialDeriv i
  have hreal :
      (∫ t in Icc 0 T, a t *
        (∫ x, ∂[k] (fun y ↦ (p - q) (t, y)) x * laplacian ψ x)) =
        ∑ i : Fin 3, ∑ j : Fin 3, ∫ x, tensorAverage T a u v i j x *
          ∂[i] ∂[j] ∂[k] ψ x := by
    have hi (i j : Fin 3) : IntegrableOn (fun t ↦ a t * (∫ x, tensorDiff u v t i j x *
        ∂[i] ∂[j] ∂[k] ψ x)) (Icc 0 T) :=
      (ha.continuous.continuousOn.mul
        (PressureTemporalIdentity.tensor_test_continuousOn H.smooth_u.continuousOn
          H.smooth_v.continuousOn (hD i j).continuous (hC i j) i j)).integrableOn_Icc
    have hpoint : (fun t ↦ a t *
        (∫ x, ∂[k] (fun y ↦ (p - q) (t, y)) x * laplacian ψ x)) =
        (fun t ↦ a t * (∑ i : Fin 3, ∑ j : Fin 3, ∫ x, tensorDiff u v t i j x *
          ∂[i] ∂[j] ∂[k] ψ x)) := by
      funext t
      by_cases ht : t ∈ Ioo 0 T
      · rw [gradient_poisson_test H.smooth_u H.smooth_v H.smooth_p H.smooth_q ht
          H.div_u H.div_v (H.equation t ht) hψ hcψ k]
      · have hat : a t = 0 := image_eq_zero_of_notMem_tsupport (fun h ↦ ht (hsupp h))
        simp only [hat, zero_mul]
    rw [hpoint]
    simp only [Finset.mul_sum]
    rw [integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ (fun j _ ↦ hi i j))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ (fun j _ ↦ hi i j)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact (tensorAverage_pairing (ψ := (∂[i] ∂[j] ∂[k] ψ))
      H ha.continuous.continuousOn (hD i j) (hC i j) i j).symm
  have htest (i j : Fin 3) :
      partialCLM i (partialCLM j (partialCLM k (realTest ψ hψ hcψ))) =
        realTest _ (hD i j) (hC i j) :=
    (congrArg (fun t ↦ partialCLM i (partialCLM j t))
      (partialCLM_realTest ψ hψ hcψ k)).trans
      ((congrArg (partialCLM i) (partialCLM_realTest (∂[k] ψ)
        (contDiff_top_partialDeriv hψ) (hcψ.partialDeriv k) j)).trans
        (partialCLM_realTest (∂[j] ∂[k] ψ)
          (contDiff_top_partialDeriv (contDiff_top_partialDeriv hψ))
          ((hcψ.partialDeriv k).partialDeriv j) i))
  simp only [htest]
  change _ = ∑ i : Fin 3, ∑ j : Fin 3, ∫ x, (tensorAverage T a u v i j x : ℂ) *
    ((∂[i] ∂[j] ∂[k] ψ x : ℝ) : ℂ)
  simpa only [← Complex.ofReal_mul, integral_complex_ofReal, Complex.ofReal_sum] using
    congrArg Complex.ofReal hreal

/-- The averaged physical-minus-canonical pressure-gradient functional is
harmonic on every compact real test, by the two Poisson identities. -/
private theorem averaged_value_real_harmonic {T : ℝ} {u v : VelocityField} {p q : PressureField}
    (H : Hypotheses T u v p q) {a : ℝ → ℝ}
    (ha : ContDiff ℝ ∞ a) (hsupp : tsupport a ⊆ Ioo 0 T)
    {ψ : ℝ^3 → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ) (k : Fin 3) :
    averagedPressureDifferenceValue (velocityAverage T a u v k)
      (velocityAverage T (deriv a) u v k) (tensorAverage T a u v) k
        (laplacianCLM (realTest ψ hψ hcψ)) = 0 := by
  calc
    _ = ((∫ t in Icc 0 T, a t *
        (∫ x, ∂[k] (fun y ↦ (p - q) (t, y)) x * laplacian ψ x) : ℝ) : ℂ) +
        ∑ i : Fin 3, ∑ j : Fin 3, pressurePair i j (tensorAverage T a u v i j)
          (partialCLM k (laplacianCLM (realTest ψ hψ hcψ))) := by
      simpa only [laplacianCLM_realTest] using
        averaged_value_realTest H ha hsupp (hψ.coordinate_laplacian (by simp))
          hcψ.coordinate_laplacian k
    _ = ((∫ t in Icc 0 T, a t *
        (∫ x, ∂[k] (fun y ↦ (p - q) (t, y)) x * laplacian ψ x) : ℝ) : ℂ) -
        (∑ i : Fin 3, ∑ j : Fin 3, ∫ x, (tensorAverage T a u v i j x : ℂ) *
          partialCLM i (partialCLM j (partialCLM k (realTest ψ hψ hcψ))) x) := by
      simp only [partial_laplacian_realTest, RieszTestOperators.pressurePair_laplacianCLM,
        Finset.sum_neg_distrib, sub_eq_add_neg]
    _ = 0 := by
      rw [averaged_gradient_poisson_complex H ha hsupp hψ hcψ k, sub_self]

/-- The `H³` bound and compact harmonicity force the whole averaged
functional to vanish. No representative of the physical pressure on Schwartz
tests has been introduced. -/
private theorem averaged_value_zero {T : ℝ} {u v : VelocityField} {p q : PressureField}
    (H : Hypotheses T u v p q) {a : ℝ → ℝ}
    (ha : ContDiff ℝ ∞ a) (hsupp : tsupport a ⊆ Ioo 0 T) (k : Fin 3) (ψ : ComplexTest) :
    averagedPressureDifferenceValue (velocityAverage T a u v k)
      (velocityAverage T (deriv a) u v k) (tensorAverage T a u v) k ψ = 0 := by
  have hW0 : MemLp (velocityAverage T a u v k) 2 :=
    timeAverage_difference_component_memLp_two ha.continuous.continuousOn
      H.smooth_u.continuousOn H.smooth_v.continuousOn H.energy_u H.energy_v k
  have hW1 : MemLp (velocityAverage T (deriv a) u v k) 2 :=
    timeAverage_difference_component_memLp_two (ha.continuous_deriv (by simp)).continuousOn
      H.smooth_u.continuousOn H.smooth_v.continuousOn H.energy_u H.energy_v k
  have hG (i j : Fin 3) : Integrable (tensorAverage T a u v i j) :=
    timeAverage_tensorDiff_integrable ha.continuous.continuousOn H.smooth_u.continuousOn
      H.smooth_v.continuousOn H.energy_u H.energy_v i j
  let F : ComplexTest →ₗ[ℂ] ℂ := averagedPressureDifference (velocityAverage T a u v k)
    (velocityAverage T (deriv a) u v k) (tensorAverage T a u v) hW0 hW1 hG k
  obtain ⟨C, hC, hbound⟩ := averagedPressureDifference_bound hW0 hW1 hG k
  have hharmonic : ∀ φ : ComplexTest, HasCompactSupport (φ : ℝ^3 → ℂ) →
      F (laplacianCLM φ) = 0 := by
    apply compact_harmonic_of_real F
    intro φ hφ hcφ
    simpa only [F, averagedPressureDifference_apply] using
      averaged_value_real_harmonic H ha hsupp hφ hcφ k
  have hz : F = 0 := eq_zero_of_compact_harmonic F hC hbound hharmonic
  have hvalue : F ψ = 0 := by rw [hz]; rfl
  simpa only [F, averagedPressureDifference_apply] using hvalue

/-- The uniform tensor bound and spatial decay of a Riesz test give
continuity of its canonical pairing in time, including the slab endpoints. -/
private theorem pressurePair_continuousOn {T : ℝ} {u v : VelocityField} {p q : PressureField}
    (H : Hypotheses T u v p q) (i j : Fin 3) (ψ : ComplexTest) :
    ContinuousOn (fun t ↦ pressurePair i j (tensorDiff u v t i j) ψ) (Icc 0 T) := by
  obtain ⟨M, _, hM⟩ := H.tensor_bound
  exact WeakTimeContinuity.continuousOn_pairing
    (continuousOn_tensorDiff_field H.smooth_u.continuousOn H.smooth_v.continuousOn i j)
    (fun t ht ↦ (hM t ht i j).1) (fun t ht ↦ (hM t ht i j).2)
    (RieszTestOperators.continuous_rieszTest i j ψ)
    (RieszTestOperators.rieszTest_tendsto_zero i j ψ)

/-- The canonical pressure pairing is continuous in time. -/
private theorem canonical_sum_continuousOn {T : ℝ} {u v : VelocityField} {p q : PressureField}
    (H : Hypotheses T u v p q) (ψ : ComplexTest) :
    ContinuousOn (fun t ↦ ∑ i : Fin 3, ∑ j : Fin 3,
      pressurePair i j (tensorDiff u v t i j) ψ) (Icc 0 T) :=
  continuousOn_finsetSum _ (fun i _ ↦
    continuousOn_finsetSum _ (fun j _ ↦ pressurePair_continuousOn H i j ψ))

/-- The canonical pressure pairing of the tensor average is the time average of the pairings. -/
private theorem canonical_sum_timeAverage {T : ℝ} {u v : VelocityField} {p q : PressureField}
    (H : Hypotheses T u v p q) {a : ℝ → ℝ} (ha : ContinuousOn a (Icc 0 T))
    (ψ : ComplexTest) :
    (∑ i : Fin 3, ∑ j : Fin 3, pressurePair i j (tensorAverage T a u v i j) ψ) =
      ∫ t in Icc 0 T, (a t : ℂ) *
        (∑ i : Fin 3, ∑ j : Fin 3, pressurePair i j (tensorDiff u v t i j) ψ) := by
  have hi (i j : Fin 3) : IntegrableOn (fun t ↦
      (a t : ℂ) * pressurePair i j (tensorDiff u v t i j) ψ) (Icc 0 T) :=
    ((Complex.continuous_ofReal.comp_continuousOn ha).mul
      (pressurePair_continuousOn H i j ψ)).integrableOn_Icc
  have hsum : (∑ i : Fin 3, ∑ j : Fin 3, pressurePair i j (tensorAverage T a u v i j) ψ) =
      ∑ i : Fin 3, ∑ j : Fin 3, ∫ t in Icc 0 T,
        (a t : ℂ) * pressurePair i j (tensorDiff u v t i j) ψ := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    -- Fubini: the Riesz test is bounded, so the uniform tensor `L¹` bound controls the product.
    obtain ⟨M, _, hM⟩ := H.tensor_bound
    obtain ⟨C, _, hC⟩ := RieszTestOperators.exists_bound_rieszTest i j ψ
    exact timeAverage_complex_pairing_of_bounded ha
      (continuousOn_tensorDiff_field H.smooth_u.continuousOn H.smooth_v.continuousOn i j)
      (fun t ht ↦ (hM t ht i j).1) (fun t ht ↦ (hM t ht i j).2)
      (RieszTestOperators.continuous_rieszTest i j ψ) ⟨C, hC⟩
  rw [hsum]
  simp only [Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ (fun j _ ↦ hi i j))]
  apply Finset.sum_congr rfl
  intro i _
  exact (integral_finsetSum _ (fun j _ ↦ hi i j)).symm

/-- Every compact temporal test annihilates the difference between the
physical and canonical pressure gradients, at a fixed compact spatial test. -/
private theorem time_test_gradient_difference_zero {T : ℝ} {u v : VelocityField}
    {p q : PressureField} (H : Hypotheses T u v p q) {a : ℝ → ℝ}
    (ha : ContDiff ℝ ∞ a) (hsupp : tsupport a ⊆ Ioo 0 T)
    {ψ : ℝ^3 → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ) (k : Fin 3) :
    (∫ t in Icc 0 T, a t •
      (((∫ x, ∂[k] (fun y ↦ (p - q) (t, y)) x * ψ x : ℝ) : ℂ) +
        ∑ i : Fin 3, ∑ j : Fin 3, pressurePair i j (tensorDiff u v t i j)
          (partialCLM k (realTest ψ hψ hcψ)))) = 0 := by
  let P : ℝ → ℝ := fun t ↦ ∫ x, ∂[k] (fun y ↦ (p - q) (t, y)) x * ψ x
  let Ψ := partialCLM k (realTest ψ hψ hcψ)
  let Q : ℝ → ℂ := fun t ↦ ∑ i : Fin 3, ∑ j : Fin 3,
    pressurePair i j (tensorDiff u v t i j) Ψ
  have hP : ContinuousOn P (Ioo 0 T) :=
    pressure_gradient_pairing_continuousOn H.smooth_p H.smooth_q hψ hcψ k
  have hPweight : Continuous (fun t ↦ a t * P t) :=
    PressureTemporalIdentity.continuous_cutoff_mul ha.continuous hP isOpen_Ioo hsupp
  have hiP : IntegrableOn (fun t ↦ (a t : ℂ) * (P t : ℂ)) (Icc 0 T) := by
    have hi : IntegrableOn (fun t ↦ ((a t * P t : ℝ) : ℂ)) (Icc 0 T) :=
      (Complex.continuous_ofReal.comp hPweight).continuousOn.integrableOn_Icc
    simpa only [Complex.ofReal_mul] using hi
  have hQ : ContinuousOn Q (Icc 0 T) := canonical_sum_continuousOn H Ψ
  have hiQ : IntegrableOn (fun t ↦ (a t : ℂ) * Q t) (Icc 0 T) :=
    ContinuousOn.integrableOn_Icc
      ((Complex.continuous_ofReal.comp_continuousOn ha.continuous.continuousOn).mul hQ)
  have hz := averaged_value_zero H ha hsupp k (realTest ψ hψ hcψ)
  rw [averaged_value_realTest H ha hsupp hψ hcψ k] at hz
  change (((∫ t in Icc 0 T, a t * P t : ℝ) : ℂ) +
    ∑ i : Fin 3, ∑ j : Fin 3, pressurePair i j (tensorAverage T a u v i j) Ψ) = 0 at hz
  rw [canonical_sum_timeAverage H ha.continuous.continuousOn Ψ] at hz
  change (∫ t in Icc 0 T, a t • ((P t : ℂ) + Q t)) = 0
  simp only [Complex.real_smul, mul_add]
  rw [integral_add hiP hiQ]
  simp only [← Complex.ofReal_mul, integral_complex_ofReal]
  exact hz

/-- The pressure gradient identification `∫ ∂ₖ(p - q) ψ = -Re ∑ᵢⱼ ⟨gᵢⱼ, RᵢRⱼ ∂ₖψ⟩` at every
interior time, for every compact smooth test `ψ`. The functional
`t ↦ ∫ ∂ₖ(p - q) ψ + ∑ᵢⱼ ⟨gᵢⱼ, RᵢRⱼ ∂ₖψ⟩` is continuous on `(0, T)` and every time test
annihilates it, so it vanishes. -/
theorem gradient_recovery {T t : ℝ} {u v : VelocityField} {p q : PressureField}
    (H : Hypotheses T u v p q) (ht : t ∈ Ioo 0 T)
    {ψ : ℝ^3 → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ) (k : Fin 3) :
    (∫ x, ∂[k] (fun y ↦ (p - q) (t, y)) x * ψ x) =
      -(∑ i : Fin 3, ∑ j : Fin 3, pressurePair i j (tensorDiff u v t i j)
        (partialCLM k (realTest ψ hψ hcψ))).re := by
  have hP := pressure_gradient_pairing_continuousOn H.smooth_p H.smooth_q hψ hcψ k
  have hQ := canonical_sum_continuousOn H (partialCLM k (realTest ψ hψ hcψ))
  have hcontinuous := (Complex.continuous_ofReal.comp_continuousOn hP).add
    (hQ.mono Ioo_subset_Icc_self)
  have hzero := TemporalTestUniqueness.eq_zero_on_Ioo_of_setIntegral_tests hcontinuous (by
    intro a ha _hca hsupp
    exact time_test_gradient_difference_zero H ha hsupp hψ hcψ k)
  simpa only [Function.comp_apply, Complex.ofReal_re, Complex.neg_re] using
    congrArg Complex.re (eq_neg_of_add_eq_zero_left (hzero t ht))

end NavierStokesR3.PressureRecovery
