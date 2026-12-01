/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.R3.Sobolev.LpNormTools
-- Makes ℝ's operations and other definitions irreducible outside modules; proofs here need it.
import CAS.Irreducible

/-!
# Finite-energy bounds for whole-space comparison

The hypotheses here concern only square integrability and
measurability. In particular, the comparison field need not have compact
support or any globally bounded derivative.

## Main results

* `uniformFiniteEnergy_sub`: uniform finite energy passes to the difference of two velocities.
* `uniformFiniteEnergy_lpNorm_two_bound`: a uniform `L²` bound from finite energy.
* `uniformFiniteEnergy_tensorDiff_bound`: a uniform `L¹` bound for the advection tensors.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Lemma 10.5: the bounds `‖w(t)‖₂ ≤ C_T` and `∑ ‖gᵢⱼ(t)‖₁ ≤ C_T`.
-/

noncomputable section

open Set MeasureTheory
open scoped ContDiff ENNReal

namespace NavierStokesR3.Comparison

open ProblemStatement

/-- The explicit square-integrability condition is the usual `MemLp` condition
once measurability of the velocity slice is known. -/
theorem squareIntegrableAtTime_iff_memLp {u : VelocityField} {t : ℝ}
    (hu : AEStronglyMeasurable (fun x : ℝ^3 ↦ u (t, x)) volume) :
    SquareIntegrableAtTime u t ↔ MemLp (fun x : ℝ^3 ↦ u (t, x)) 2 volume :=
  (memLp_two_iff_integrable_sq_norm hu).symm

/-- Joint continuity on a time slab gives continuity of every spatial slice,
including a boundary time. -/
theorem continuous_slice_of_continuousOn {times : Set ℝ} {u : VelocityField}
    (hu : ContinuousOn u (times ×ˢ univ)) {t : ℝ} (ht : t ∈ times) :
    Continuous (fun x : ℝ^3 ↦ u (t, x)) :=
  hu.comp_continuous (continuous_const.prodMk continuous_id) fun x ↦ ⟨ht, mem_univ x⟩

/-- Uniform finite energy is stable under taking the velocity difference, since
`‖a - b‖² ≤ 2 (‖a‖² + ‖b‖²)`. -/
theorem uniformFiniteEnergy_sub {times : Set ℝ} {u v : VelocityField}
    (hu_meas : ∀ t ∈ times,
      AEStronglyMeasurable (fun x : ℝ^3 ↦ u (t, x)) volume)
    (hv_meas : ∀ t ∈ times,
      AEStronglyMeasurable (fun x : ℝ^3 ↦ v (t, x)) volume)
    (hu : UniformFiniteEnergy times u) (hv : UniformFiniteEnergy times v) :
    UniformFiniteEnergy times (fun z ↦ u z - v z) := by
  obtain ⟨Eu, hEu, hu⟩ := hu
  obtain ⟨Ev, hEv, hv⟩ := hv
  refine ⟨2 * (Eu + Ev), by positivity, fun t ht ↦ ?_⟩
  obtain ⟨hu_sq, hu_bound⟩ := hu t ht
  obtain ⟨hv_sq, hv_bound⟩ := hv t ht
  have hf := (squareIntegrableAtTime_iff_memLp (hu_meas t ht)).1 hu_sq
  have hg := (squareIntegrableAtTime_iff_memLp (hv_meas t ht)).1 hv_sq
  have hfg_sq := (memLp_two_iff_integrable_sq_norm (hf.sub hg).aestronglyMeasurable).1 (hf.sub hg)
  refine ⟨hfg_sq, ?_⟩
  have hdiff : l2Sq (fun x ↦ u (t, x) - v (t, x)) ≤
      2 * (l2Sq (fun x ↦ u (t, x)) + l2Sq (fun x ↦ v (t, x))) := by
    calc
      l2Sq (fun x ↦ u (t, x) - v (t, x)) ≤
          ∫ x : ℝ^3, 2 * (‖u (t, x)‖ ^ 2 + ‖v (t, x)‖ ^ 2) :=
        integral_mono hfg_sq ((hu_sq.add hv_sq).const_mul 2) fun x ↦ by
          have h := mul_self_le_mul_self (norm_nonneg _) (norm_sub_le (u (t, x)) (v (t, x)))
          nlinarith [sq_nonneg (‖u (t, x)‖ - ‖v (t, x)‖)]
      _ = _ := by
        rw [integral_const_mul, integral_add hu_sq hv_sq]
        rfl
  dsimp [kineticEnergy, l2Sq] at hu_bound hv_bound hdiff ⊢
  linarith

/-- A kinetic-energy bound is also a bound for the squared `L²` norm. -/
theorem uniformFiniteEnergy_l2Sq_bound {times : Set ℝ} {u : VelocityField}
    (hu : UniformFiniteEnergy times u) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ times,
      SquareIntegrableAtTime u t ∧ l2Sq (fun x ↦ u (t, x)) ≤ M := by
  obtain ⟨E, hE, hu⟩ := hu
  refine ⟨2 * E, by positivity, ?_⟩
  intro t ht
  obtain ⟨hint, hbound⟩ := hu t ht
  refine ⟨hint, ?_⟩
  dsimp [kineticEnergy, l2Sq] at hbound ⊢
  linarith

/-- A single `L¹` bound works for all times and all tensor components. -/
theorem uniformFiniteEnergy_tensorDiff_bound {times : Set ℝ} {u v : VelocityField}
    (hu_meas : ∀ t ∈ times,
      AEStronglyMeasurable (fun x : ℝ^3 ↦ u (t, x)) volume)
    (hv_meas : ∀ t ∈ times,
      AEStronglyMeasurable (fun x : ℝ^3 ↦ v (t, x)) volume)
    (hu : UniformFiniteEnergy times u) (hv : UniformFiniteEnergy times v) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ times, ∀ i j : Fin 3,
      Integrable (tensorDiff u v t i j) volume ∧
        (∫ x : ℝ^3, ‖tensorDiff u v t i j x‖) ≤ M := by
  obtain ⟨Mu, hMu, hu⟩ := uniformFiniteEnergy_l2Sq_bound hu
  obtain ⟨Mv, hMv, hv⟩ := uniformFiniteEnergy_l2Sq_bound hv
  refine ⟨Mu + Mv, add_nonneg hMu hMv, ?_⟩
  intro t ht i j
  obtain ⟨hu_sq, hu_bound⟩ := hu t ht
  obtain ⟨hv_sq, hv_bound⟩ := hv t ht
  have hc (a : ℝ^3) : ‖a i * a j‖ ≤ ‖a‖ ^ 2 := by
    rw [norm_mul, pow_two]
    exact mul_le_mul (PiLp.norm_apply_le a i) (PiLp.norm_apply_le a j)
      (norm_nonneg _) (norm_nonneg _)
  have hle (x : ℝ^3) : ‖tensorDiff u v t i j x‖ ≤ ‖u (t, x)‖ ^ 2 + ‖v (t, x)‖ ^ 2 :=
    (norm_sub_le _ _).trans (add_le_add (hc _) (hc _))
  have hm (w : VelocityField) (hw : AEStronglyMeasurable (fun x : ℝ^3 ↦ w (t, x)) volume)
      (k : Fin 3) : AEStronglyMeasurable (fun x ↦ w (t, x) k) volume :=
    (EuclideanSpace.proj k : ℝ^3 →L[ℝ] ℝ).continuous.comp_aestronglyMeasurable hw
  have hint : Integrable (tensorDiff u v t i j) volume :=
    (hu_sq.add hv_sq).mono' (((hm u (hu_meas t ht) i).mul (hm u (hu_meas t ht) j)).sub
      ((hm v (hv_meas t ht) i).mul (hm v (hv_meas t ht) j))) (ae_of_all _ hle)
  refine ⟨hint, ?_⟩
  calc
    (∫ x : ℝ^3, ‖tensorDiff u v t i j x‖) ≤
        ∫ x : ℝ^3, ‖u (t, x)‖ ^ 2 + ‖v (t, x)‖ ^ 2 :=
      integral_mono hint.norm (hu_sq.add hv_sq) hle
    _ = l2Sq (fun x ↦ u (t, x)) + l2Sq (fun x ↦ v (t, x)) := integral_add hu_sq hv_sq
    _ ≤ Mu + Mv := add_le_add hu_bound hv_bound

/-- The finite energy hypothesis gives a uniform bound for the ordinary `L²`
norm, with membership in `L²` recorded explicitly. -/
theorem uniformFiniteEnergy_lpNorm_two_bound {times : Set ℝ} {u : VelocityField}
    (hu_meas : ∀ t ∈ times,
      AEStronglyMeasurable (fun x : ℝ^3 ↦ u (t, x)) volume)
    (hu : UniformFiniteEnergy times u) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ times,
      MemLp (fun x : ℝ^3 ↦ u (t, x)) 2 volume ∧
        comparisonLpNorm 2 (fun x ↦ u (t, x)) ≤ M := by
  obtain ⟨M, _, hM⟩ := uniformFiniteEnergy_l2Sq_bound hu
  refine ⟨Real.sqrt M, Real.sqrt_nonneg M, ?_⟩
  intro t ht
  obtain ⟨hint, hbound⟩ := hM t ht
  have hLp := (squareIntegrableAtTime_iff_memLp (hu_meas t ht)).1 hint
  refine ⟨hLp, ?_⟩
  rw [LpNormTools.lpNorm_two_eq_sqrt_l2Sq hLp.aestronglyMeasurable]
  exact Real.sqrt_le_sqrt hbound

/-- The uniform tensor estimate in the common `comparisonLpNorm` notation. -/
theorem uniformFiniteEnergy_tensorDiff_lpNorm_one_bound {times : Set ℝ}
    {u v : VelocityField}
    (hu_meas : ∀ t ∈ times,
      AEStronglyMeasurable (fun x : ℝ^3 ↦ u (t, x)) volume)
    (hv_meas : ∀ t ∈ times,
      AEStronglyMeasurable (fun x : ℝ^3 ↦ v (t, x)) volume)
    (hu : UniformFiniteEnergy times u) (hv : UniformFiniteEnergy times v) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ times, ∀ i j : Fin 3,
      Integrable (tensorDiff u v t i j) volume ∧ comparisonLpNorm 1 (tensorDiff u v t i j) ≤ M := by
  obtain ⟨M, hM, hbound⟩ := uniformFiniteEnergy_tensorDiff_bound hu_meas hv_meas hu hv
  refine ⟨M, hM, ?_⟩
  intro t ht i j
  obtain ⟨hint, hle⟩ := hbound t ht i j
  refine ⟨hint, ?_⟩
  rwa [comparisonLpNorm, MeasureTheory.lpNorm_one_eq_integral_norm hint.aestronglyMeasurable]

end NavierStokesR3.Comparison
