/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.R3.Comparison.FiniteEnergy
-- Makes ℝ's operations and other definitions irreducible outside modules; proofs here need it.
import CAS.Irreducible

/-!
# Time averages of finite-energy fields

These averages use the ordinary Bochner integral on a finite closed time
interval. Their spatial integrability follows from joint continuity and the
uniform spatial integral bounds; no time derivative or global spatial
derivative bound is used.

## Main definitions

* `timeAverage`: the time average against a scalar weight.

## Main results

* `memLp_two_timeIntegral`: time integration preserves spatial square integrability.
* `timeAverage_complex_pairing_of_memLp_two`: Fubini for the pairing with an `L²` test.
-/

noncomputable section

open Set MeasureTheory
open scoped ENNReal InnerProductSpace

namespace NavierStokesR3.Comparison

open ProblemStatement

/-- The time average against a scalar weight on the comparison interval. -/
def timeAverage {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ℝ) (a : ℝ → ℝ) (f : SpaceTime → E) (x : ℝ^3) : E :=
  ∫ t in Icc 0 T, a t • f (t, x)

/-- Joint continuity supplies measurability for the product of restricted
time measure and ordinary spatial volume. -/
private theorem aestronglyMeasurable_slab {E : Type*} [NormedAddCommGroup E]
    {T : ℝ} {f : SpaceTime → E} (hf : ContinuousOn f (slab 0 T)) :
    AEStronglyMeasurable f
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure ℝ^3)) := by
  rw [Measure.restrict_prod_eq_prod_univ]
  exact hf.aestronglyMeasurable (measurableSet_Icc.prod MeasurableSet.univ)

/-- An integrable bound on the spatial norm integrals proves integrability on
the whole slab. -/
private theorem integrable_slab_of_integral_norm_le {E : Type*} [NormedAddCommGroup E]
    {T : ℝ} {f : SpaceTime → E} {B : ℝ → ℝ}
    (hf : ContinuousOn f (slab 0 T))
    (hslice : ∀ t ∈ Icc 0 T, Integrable (fun x : ℝ^3 ↦ f (t, x)))
    (hB : IntegrableOn B (Icc 0 T))
    (hbound : ∀ t ∈ Icc 0 T, (∫ x : ℝ^3, ‖f (t, x)‖) ≤ B t) :
    Integrable f
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure ℝ^3)) := by
  have hmeas := aestronglyMeasurable_slab hf
  apply (integrable_prod_iff hmeas).2
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact hslice t ht
  · apply hB.mono' hmeas.norm.integral_prod_right'
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    simpa only [Real.norm_of_nonneg (integral_nonneg (fun x : ℝ^3 ↦ norm_nonneg (f (t, x))))]
      using hbound t ht

/-- Weighting by a continuous scalar preserves slab continuity. -/
private theorem continuousOn_time_weight {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ} {a : ℝ → ℝ} {f : SpaceTime → E}
    (ha : ContinuousOn a (Icc 0 T)) (hf : ContinuousOn f (slab 0 T)) :
    ContinuousOn (fun z : SpaceTime ↦ a z.1 • f z) (slab 0 T) :=
  (ha.comp continuous_fst.continuousOn (fun _ ↦ And.left)).smul hf

/-- A field with a uniform spatial `L¹` bound has an integrable weighted
integrand on the time-space slab. -/
private theorem timeAverage_integrand_integrable {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {T M : ℝ} {a : ℝ → ℝ} {f : SpaceTime → E}
    (ha : ContinuousOn a (Icc 0 T)) (hf : ContinuousOn f (slab 0 T))
    (hslice : ∀ t ∈ Icc 0 T, Integrable (fun x : ℝ^3 ↦ f (t, x)))
    (hbound : ∀ t ∈ Icc 0 T, (∫ x : ℝ^3, ‖f (t, x)‖) ≤ M) :
    Integrable (fun z : SpaceTime ↦ a z.1 • f z)
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure ℝ^3)) := by
  apply integrable_slab_of_integral_norm_le (continuousOn_time_weight ha hf)
    (fun t ht ↦ (hslice t ht).smul (a t))
    (ha.norm.integrableOn_Icc.mul_const M)
  intro t ht
  simp only [norm_smul]
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (hbound t ht) (norm_nonneg _)

/-- Cauchy-Schwarz for a Bochner integral over a finite measure space. -/
private theorem norm_integral_sq_le_measure_mul_integral_sq
    {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure α} [IsFiniteMeasure μ] {f : α → E} (hf : MemLp f 2 μ) :
    ‖∫ x, f x ∂μ‖ ^ 2 ≤ μ.real univ * ∫ x, ‖f x‖ ^ 2 ∂μ := by
  have hholder : (∫ x, ‖f x‖ ∂μ) ≤
      Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂μ) * Real.sqrt (μ.real univ) := by
    have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
      (f := fun x ↦ ‖f x‖) (g := fun _ : α ↦ (1 : ℝ))
      (Filter.Eventually.of_forall (fun x ↦ norm_nonneg (f x)))
      (Filter.Eventually.of_forall (fun _ : α ↦ zero_le_one))
      (by simpa using hf.norm)
      (by simpa using (memLp_const (μ := μ) (p := (2 : ℝ≥0∞)) (1 : ℝ)))
    simpa only [mul_one, Real.rpow_two, one_pow, integral_const, smul_eq_mul,
      ← Real.sqrt_eq_rpow] using h
  have hnorm := (norm_integral_le_integral_norm f).trans hholder
  have hsq := mul_self_le_mul_self (norm_nonneg (∫ x, f x ∂μ)) hnorm
  have hsq' : ‖∫ x, f x ∂μ‖ ^ 2 ≤
      (Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂μ) * Real.sqrt (μ.real univ)) ^ 2 := by linarith
  calc
    ‖∫ x, f x ∂μ‖ ^ 2 ≤
        (Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂μ) * Real.sqrt (μ.real univ)) ^ 2 := hsq'
    _ = μ.real univ * ∫ x, ‖f x‖ ^ 2 ∂μ := by
      rw [mul_pow, Real.sq_sqrt (integral_nonneg (fun x ↦ sq_nonneg ‖f x‖)),
        Real.sq_sqrt (show 0 ≤ μ.real univ from ENNReal.toReal_nonneg)]
      ring

/-- Integrating in the finite time variable sends a square-integrable joint
field to a square-integrable spatial field. -/
private theorem memLp_two_timeIntegral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {T : ℝ} {f : SpaceTime → E}
    (hf : AEStronglyMeasurable f
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure ℝ^3)))
    (hsq : Integrable (fun z : SpaceTime ↦ ‖f z‖ ^ 2)
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure ℝ^3))) :
    MemLp (fun x : ℝ^3 ↦ ∫ t in Icc 0 T, f (t, x)) 2 volume := by
  have havg := hf.prod_swap.integral_prod_right'
  apply (memLp_two_iff_integrable_sq_norm havg).2
  apply (hsq.integral_prod_right.const_mul
    (((volume : Measure ℝ).restrict (Icc 0 T)).real univ)).mono' (havg.norm.pow 2)
  filter_upwards [hsq.prod_left_ae, hf.prod_swap.prodMk_left] with x hxint hxmeas
  have hxtwo := (memLp_two_iff_integrable_sq_norm hxmeas).2 hxint
  simpa only [Pi.pow_apply, norm_pow, norm_norm, Prod.swap_prod_mk] using
    norm_integral_sq_le_measure_mul_integral_sq hxtwo

/-- Coordinate square-integral bounds for the difference field. -/
theorem uniformFiniteEnergy_difference_component_l2Sq_bound {T : ℝ}
    {u v : VelocityField}
    (hu_cont : ContinuousOn u (slab 0 T)) (hv_cont : ContinuousOn v (slab 0 T))
    (hu : UniformFiniteEnergy (Icc 0 T) u) (hv : UniformFiniteEnergy (Icc 0 T) v)
    (k : Fin 3) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc 0 T,
      Integrable (fun x : ℝ^3 ↦ ‖(u (t, x) - v (t, x)) k‖ ^ 2) ∧
        (∫ x : ℝ^3, ‖(u (t, x) - v (t, x)) k‖ ^ 2) ≤ M := by
  obtain ⟨M, hM0, hM⟩ := uniformFiniteEnergy_l2Sq_bound
    (uniformFiniteEnergy_sub
      (fun _ ht ↦ (continuous_slice_of_continuousOn hu_cont ht).aestronglyMeasurable)
      (fun _ ht ↦ (continuous_slice_of_continuousOn hv_cont ht).aestronglyMeasurable) hu hv)
  refine ⟨M, hM0, fun t ht ↦ ?_⟩
  have humeas : AEStronglyMeasurable (fun x : ℝ^3 ↦ u (t, x) - v (t, x)) volume :=
    (continuous_slice_of_continuousOn (hu_cont.sub hv_cont) ht).aestronglyMeasurable
  have hscalar := ((squareIntegrableAtTime_iff_memLp humeas).1 (hM t ht).1).of_le
    ((EuclideanSpace.proj k : ℝ^3 →L[ℝ] ℝ).continuous.comp_aestronglyMeasurable humeas)
    (Filter.Eventually.of_forall fun x ↦ PiLp.norm_apply_le (u (t, x) - v (t, x)) k)
  have hscalarSq := (memLp_two_iff_integrable_sq_norm hscalar.aestronglyMeasurable).1 hscalar
  refine ⟨hscalarSq, le_trans (integral_mono hscalarSq (hM t ht).1 fun x ↦ ?_) (hM t ht).2⟩
  simpa only [pow_two, EuclideanSpace.coe_proj] using
    mul_self_le_mul_self (norm_nonneg _) (PiLp.norm_apply_le (u (t, x) - v (t, x)) k)

/-- A scalar coordinate of the averaged difference is in `L²`, including
when the continuous weight is a derivative of a time test function. -/
theorem timeAverage_difference_component_memLp_two {T : ℝ} {a : ℝ → ℝ}
    {u v : VelocityField} (ha : ContinuousOn a (Icc 0 T))
    (hu_cont : ContinuousOn u (slab 0 T)) (hv_cont : ContinuousOn v (slab 0 T))
    (hu : UniformFiniteEnergy (Icc 0 T) u) (hv : UniformFiniteEnergy (Icc 0 T) v)
    (k : Fin 3) :
    MemLp (timeAverage T a (fun z : SpaceTime ↦ (u z - v z) k)) 2 volume := by
  obtain ⟨M, _, hM⟩ :=
    uniformFiniteEnergy_difference_component_l2Sq_bound hu_cont hv_cont hu hv k
  have hf : ContinuousOn (fun z : SpaceTime ↦ (u z - v z) k) (slab 0 T) :=
    (EuclideanSpace.proj k : ℝ^3 →L[ℝ] ℝ).continuous.comp_continuousOn (hu_cont.sub hv_cont)
  have hF := continuousOn_time_weight ha hf
  refine memLp_two_timeIntegral (aestronglyMeasurable_slab hF) ?_
  refine integrable_slab_of_integral_norm_le (hF.norm.pow 2) (fun t ht ↦ ?_)
    ((ha.norm.pow 2).integrableOn_Icc.mul_const M) fun t ht ↦ ?_
  · simpa only [norm_smul, mul_pow] using (hM t ht).1.const_mul (‖a t‖ ^ 2)
  · simp only [Pi.pow_apply, norm_pow, norm_norm, norm_smul, mul_pow, norm_mul]
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hM t ht).2 (sq_nonneg _)

/-- Each nonlinear tensor component is jointly continuous on the slab. -/
theorem continuousOn_tensorDiff_field {T : ℝ} {u v : VelocityField}
    (hu : ContinuousOn u (slab 0 T)) (hv : ContinuousOn v (slab 0 T))
    (i j : Fin 3) :
    ContinuousOn (fun z : SpaceTime ↦ tensorDiff u v z.1 i j z.2) (slab 0 T) := by
  have hui := (EuclideanSpace.proj i : ℝ^3 →L[ℝ] ℝ).continuous.comp_continuousOn hu
  have huj := (EuclideanSpace.proj j : ℝ^3 →L[ℝ] ℝ).continuous.comp_continuousOn hu
  have hvi := (EuclideanSpace.proj i : ℝ^3 →L[ℝ] ℝ).continuous.comp_continuousOn hv
  have hvj := (EuclideanSpace.proj j : ℝ^3 →L[ℝ] ℝ).continuous.comp_continuousOn hv
  simpa only [tensorDiff, Prod.mk.eta, Pi.sub_apply, Pi.mul_apply, Function.comp_def,
    EuclideanSpace.coe_proj] using! (hui.mul huj).sub (hvi.mul hvj)

/-- Uniform finite kinetic energy gives spatial `L¹` for each averaged
nonlinear tensor component. -/
theorem timeAverage_tensorDiff_integrable {T : ℝ} {a : ℝ → ℝ}
    {u v : VelocityField} (ha : ContinuousOn a (Icc 0 T))
    (hu_cont : ContinuousOn u (slab 0 T)) (hv_cont : ContinuousOn v (slab 0 T))
    (hu : UniformFiniteEnergy (Icc 0 T) u) (hv : UniformFiniteEnergy (Icc 0 T) v)
    (i j : Fin 3) :
    Integrable (timeAverage T a (fun z : SpaceTime ↦ tensorDiff u v z.1 i j z.2)) := by
  obtain ⟨M, _, hM⟩ := uniformFiniteEnergy_tensorDiff_bound
    (fun t ht ↦ (continuous_slice_of_continuousOn hu_cont ht).aestronglyMeasurable)
    (fun t ht ↦ (continuous_slice_of_continuousOn hv_cont ht).aestronglyMeasurable) hu hv
  exact (timeAverage_integrand_integrable ha (continuousOn_tensorDiff_field hu_cont hv_cont i j)
    (fun t ht ↦ (hM t ht i j).1) (fun t ht ↦ (hM t ht i j).2)).integral_prod_right

/-- Fubini for a complex spatial test once the tested field has a uniform
spatial `L¹` bound. -/
private theorem timeAverage_complex_pairing_of_integrable {T M : ℝ} {a : ℝ → ℝ}
    {f : SpaceTime → ℝ} {ψ : ℝ^3 → ℂ}
    (ha : ContinuousOn a (Icc 0 T)) (hf : ContinuousOn f (slab 0 T))
    (hψ : Continuous ψ)
    (hslice : ∀ t ∈ Icc 0 T, Integrable (fun x : ℝ^3 ↦ (f (t, x) : ℂ) * ψ x))
    (hbound : ∀ t ∈ Icc 0 T, (∫ x : ℝ^3, ‖(f (t, x) : ℂ) * ψ x‖) ≤ M) :
    (∫ x : ℝ^3, ((timeAverage T a f x : ℝ) : ℂ) * ψ x) =
      ∫ t in Icc 0 T, (a t : ℂ) * (∫ x : ℝ^3, (f (t, x) : ℂ) * ψ x) := by
  have hpaircont : ContinuousOn (fun z : SpaceTime ↦ (f z : ℂ) * ψ z.2) (slab 0 T) :=
    (Complex.continuous_ofReal.comp_continuousOn hf).mul
      (hψ.comp continuous_snd).continuousOn
  have hmul (x : ℝ^3) : timeAverage T a (fun z : SpaceTime ↦ (f z : ℂ) * ψ z.2) x =
      ((timeAverage T a f x : ℝ) : ℂ) * ψ x := by
    simp only [timeAverage, ← integral_complex_ofReal, ← integral_mul_const, Complex.real_smul,
      smul_eq_mul, Complex.ofReal_mul, mul_assoc]
  rw [← funext hmul]
  change (∫ x : ℝ^3, ∫ t in Icc 0 T, a t • ((f (t, x) : ℂ) * ψ x)) = _
  rw [← integral_integral_swap (timeAverage_integrand_integrable ha hpaircont hslice hbound)]
  simp only [Complex.real_smul, integral_const_mul]

/-- Uniformly `L¹` real fields may be tested against every bounded continuous
complex function before interchanging the time and spatial integrals. -/
theorem timeAverage_complex_pairing_of_bounded {T M : ℝ} {a : ℝ → ℝ}
    {f : SpaceTime → ℝ} {ψ : ℝ^3 → ℂ}
    (ha : ContinuousOn a (Icc 0 T)) (hf : ContinuousOn f (slab 0 T))
    (hslice : ∀ t ∈ Icc 0 T, Integrable (fun x : ℝ^3 ↦ f (t, x)))
    (hbound : ∀ t ∈ Icc 0 T, (∫ x : ℝ^3, ‖f (t, x)‖) ≤ M)
    (hψ : Continuous ψ) (hψbound : ∃ C : ℝ, ∀ x : ℝ^3, ‖ψ x‖ ≤ C) :
    (∫ x : ℝ^3, ((timeAverage T a f x : ℝ) : ℂ) * ψ x) =
      ∫ t in Icc 0 T, (a t : ℂ) * (∫ x : ℝ^3, (f (t, x) : ℂ) * ψ x) := by
  obtain ⟨C, hC⟩ := hψbound
  have hC0 : 0 ≤ C := (norm_nonneg (ψ 0)).trans (hC 0)
  have hpair (t : ℝ) (ht : t ∈ Icc 0 T) :
      Integrable (fun x : ℝ^3 ↦ (f (t, x) : ℂ) * ψ x) := by
    simpa only [mul_comm] using!
      (hslice t ht).ofReal.bdd_mul hψ.aestronglyMeasurable (Filter.Eventually.of_forall hC)
  apply timeAverage_complex_pairing_of_integrable ha hf hψ hpair
    (M := C * M)
  intro t ht
  calc
    (∫ x : ℝ^3, ‖(f (t, x) : ℂ) * ψ x‖) ≤
        ∫ x : ℝ^3, C * ‖f (t, x)‖ := by
      apply integral_mono (hpair t ht).norm ((hslice t ht).norm.const_mul C)
      intro x
      change ‖(f (t, x) : ℂ) * ψ x‖ ≤ C * ‖f (t, x)‖
      rw [norm_mul, Complex.norm_real]
      exact (mul_le_mul_of_nonneg_left (hC x) (norm_nonneg _)).trans_eq (mul_comm _ _)
    _ = C * ∫ x : ℝ^3, ‖f (t, x)‖ := integral_const_mul _ _
    _ ≤ C * M := mul_le_mul_of_nonneg_left (hbound t ht) hC0

/-- A uniformly square-integrable real field can be paired with a continuous
complex `L²` spatial test before interchanging time and space. -/
theorem timeAverage_complex_pairing_of_memLp_two {T M : ℝ} {a : ℝ → ℝ}
    {f : SpaceTime → ℝ} {ψ : ℝ^3 → ℂ}
    (ha : ContinuousOn a (Icc 0 T)) (hf : ContinuousOn f (slab 0 T))
    (hslice : ∀ t ∈ Icc 0 T, Integrable (fun x : ℝ^3 ↦ ‖f (t, x)‖ ^ 2))
    (hbound : ∀ t ∈ Icc 0 T, (∫ x : ℝ^3, ‖f (t, x)‖ ^ 2) ≤ M)
    (hψcont : Continuous ψ) (hψ : MemLp ψ 2 volume) :
    (∫ x : ℝ^3, ((timeAverage T a f x : ℝ) : ℂ) * ψ x) =
      ∫ t in Icc 0 T, (a t : ℂ) * (∫ x : ℝ^3, (f (t, x) : ℂ) * ψ x) := by
  have hflp (t : ℝ) (ht : t ∈ Icc 0 T) : MemLp (fun x : ℝ^3 ↦ f (t, x)) 2 volume := by
    have hfc : ContinuousOn (fun x : ℝ^3 ↦ f (t, x)) univ :=
      hf.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun x _ ↦ ⟨ht, mem_univ x⟩)
    have hfm : AEStronglyMeasurable (fun x : ℝ^3 ↦ f (t, x)) volume := by
      simpa only [Measure.restrict_univ] using hfc.aestronglyMeasurable MeasurableSet.univ
    exact (memLp_two_iff_integrable_sq_norm hfm).2 (hslice t ht)
  -- `|f ψ| ≤ |f|² + |ψ|²` gives integrability of each slice pairing and a coarse bound.
  have hψ_sq := (memLp_two_iff_integrable_sq_norm hψ.aestronglyMeasurable).1 hψ
  have hpair (t : ℝ) (ht : t ∈ Icc 0 T) :
      Integrable (fun x : ℝ^3 ↦ (f (t, x) : ℂ) * ψ x) ∧
        (∫ x : ℝ^3, ‖(f (t, x) : ℂ) * ψ x‖) ≤ l2Sq (fun x ↦ f (t, x)) + l2Sq ψ := by
    have hf_sq := hslice t ht
    have hpoint (x : ℝ^3) : ‖(f (t, x) : ℂ) * ψ x‖ ≤ ‖f (t, x)‖ ^ 2 + ‖ψ x‖ ^ 2 := by
      rw [norm_mul, Complex.norm_real]
      nlinarith [sq_nonneg (‖f (t, x)‖ - ‖ψ x‖), norm_nonneg (f (t, x)), norm_nonneg (ψ x)]
    have hint := (hf_sq.add hψ_sq).mono' ((Complex.continuous_ofReal.comp_aestronglyMeasurable
      (hflp t ht).aestronglyMeasurable).mul hψ.aestronglyMeasurable) (.of_forall hpoint)
    exact ⟨hint, (integral_mono hint.norm (hf_sq.add hψ_sq) hpoint).trans_eq
      (integral_add hf_sq hψ_sq)⟩
  apply timeAverage_complex_pairing_of_integrable ha hf hψcont (fun t ht ↦ (hpair t ht).1)
    (M := M + l2Sq ψ)
  intro t ht
  exact (hpair t ht).2.trans (add_le_add_left (hbound t ht) (l2Sq ψ))

end NavierStokesR3.Comparison
