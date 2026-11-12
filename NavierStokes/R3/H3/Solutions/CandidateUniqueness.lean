/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.R3.H3.Energy.WeakStrong
import NavierStokes.R3.H3.Solutions.CandidateStrong
import NavierStokes.R3.H3.Energy.PressureOrthogonality
import NavierStokes.R3.Comparison.Bounds.CompactBounds

/-!
# Weak-strong uniqueness in the strong H³ class

Two strong `H³` solutions with the same force and initial data agree (`strong_unique`). The
pressure term drops out of the energy balance because a divergence-free `H¹` field is
orthogonal to every square-integrable gradient. The
candidate therefore agrees with every strong `H³` solution with its force starting from
rest on each slab `[0, T]`, `T < 1` (`candidate_unique_on_Icc_h3`).

## Main results

* `strong_unique`: uniqueness in the strong `H³` class.
* `candidate_unique_on_Icc_h3`: every strong `H³` solution from rest agrees with the
  candidate.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Theorem 1.1 in Section 10.4, second paragraph: uniqueness in the `H³` class.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology BigOperators InnerProductSpace

namespace NavierStokesR3.H3Comparison

open ProblemStatement
open NavierStokes.ProblemStatement (pressureGradient spatialDerivative coordinateVector)
open NavierStokes.ProblemStatement (partialDeriv_eq_fderiv_coordinateVector)
open NavierStokes.PeriodicUniqueness (slab)

/-- A divergence-free `H¹` field is orthogonal to every square-integrable pressure gradient. -/
private theorem integral_inner_pressureGradient_zero {w : ℝ^3 → ℝ^3}
    {dw : Fin 3 → ℝ^3 → ℝ^3} (hw : H1Approximation w dw)
    (hdiv : ∀ᵐ x ∂volume, ∑ i : Fin 3, dw i x i = 0)
    {p : PressureField} {t : ℝ} (hp : ContDiff ℝ 1 (fun x ↦ p (t, x)))
    (hg : MemLp (fun x ↦ pressureGradient p t x) 2 volume) :
    (∫ x, ⟪w x, pressureGradient p t x⟫_ℝ) = 0 := by
  have hcomponent (i : Fin 3) (x : ℝ^3) :
      pressureGradient p t x i = ∂[i] (fun y ↦ p (t, y)) x := by
    change (EuclideanSpace.proj i : ℝ^3 →L[ℝ] ℝ)
      (∑ j : Fin 3, ∂[j] (fun y ↦ p (t, y)) x • coordinateVector j) = _
    simp [map_sum, coordinateVector]
  have hgp (i : Fin 3) : MemLp (∂[i] (fun y ↦ p (t, y))) 2 volume := by
    have hh := (EuclideanSpace.proj i : ℝ^3 →L[ℝ] ℝ).comp_memLp' hg
    change MemLp (fun x ↦ pressureGradient p t x i) 2 volume at hh
    simpa only [hcomponent] using hh
  have hh := H3PressureOrthogonality.pressure_pairing_zero hw hdiv hp hgp
  convert hh using 1
  apply integral_congr_ae
  filter_upwards with x
  simp [pressureGradient, partialDeriv_eq_fderiv_coordinateVector, coordinateVector, inner_sum,
    inner_smul_right,
    EuclideanSpace.inner_single_right, mul_comm]

/-- Uniqueness in the strong `H³` class: two solutions with the same force and initial data
agree on `[0, T]`, given a bounded measurable representative `A` of `∇u`. -/
private theorem strong_unique {ν T : ℝ} (hν : 0 ≤ ν)
    {f u v : VelocityField} {p q : PressureField}
    (hu : StrongSolutionOnIcc ν f 0 T u p) (hv : StrongSolutionOnIcc ν f 0 T v q)
    (hf : ∀ t ∈ Ioo (0 : ℝ) T, MemLp (fun x ↦ f (t, x)) 2 volume)
    (A : ℝ → ℝ^3 → ℝ^3 →L[ℝ] ℝ^3) {G : ℝ} (hG : 0 ≤ G)
    (hAm : ∀ t ∈ Ioo (0 : ℝ) T, AEStronglyMeasurable (A t) volume)
    (hAb : ∀ t ∈ Ioo (0 : ℝ) T, ∀ x, ‖A t x‖ ≤ G)
    (hAe : ∀ t ∈ Ioo (0 : ℝ) T, ∀ᵐ x ∂volume, ∀ z : ℝ^3,
      A t x z = ∑ i : Fin 3, z i • hu.curve.first i (t, x))
    (hinitial : ∀ x, u (0, x) = v (0, x)) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ x, u (t, x) = v (t, x) := by
  have hpu t ht := hu.pressureGradient_memLp ht (hf t ht)
  have hpv t ht := hv.pressureGradient_memLp ht (hf t ht)
  apply strong_unique_of_pressure_pairing hν hu hv A hG hAm hAb hAe
    (fun t ht ↦ (hpu t ht).sub (hpv t ht)) _ hinitial
  intro t ht
  let hw := (hu.curve.approximation t (Ioo_subset_Icc_self ht)).sub
    (hv.curve.approximation t (Ioo_subset_Icc_self ht))
  have hd : ∀ᵐ x ∂volume,
      ∑ i : Fin 3, (hu.curve.first i (t, x) - hv.curve.first i (t, x)) i = 0 := by
    filter_upwards [hu.divergence_free t ht, hv.divergence_free t ht] with x hux hvx
    simp only [weakDivergence] at hux hvx
    simp only [PiLp.sub_apply, Finset.sum_sub_distrib, hux, hvx, sub_self]
  have hup := integral_inner_pressureGradient_zero hw.toH1Approximation hd
    (hu.pressure_C1 t ht) (hpu t ht)
  have hvp := integral_inner_pressureGradient_zero hw.toH1Approximation hd
    (hv.pressure_C1 t ht) (hpv t ht)
  have hi := integral_sub (integrable_inner_of_memLp_two hw.memLp (hpu t ht))
    (integrable_inner_of_memLp_two hw.memLp (hpv t ht))
  simp only [Pi.sub_apply] at hi hup hvp
  simp_rw [inner_sub_right]
  rw [hi, hup, hvp, sub_self]

/-- Every strong `H³` solution with the candidate's force starting from rest agrees with the
candidate on `[0, T]` for `T < 1`. -/
theorem candidate_unique_on_Icc_h3 {ν : ℝ} {u : VelocityField} {p : PressureField}
    {f : VelocityField} {K : Set ℝ^3} (hν : 0 < ν)
    (h : CandidateProperties ν u p f K) {T : ℝ} (hT : T < 1)
    {v : VelocityField} {q : PressureField} (hv : StrongSolutionOnIcc ν f 0 T v q)
    (hvzero : ∀ x, v (0, x) = 0) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ x, u (t, x) = v (t, x) := by
  let hu := (candidateStrongH3Solution h).onShorterInterval T ⟨hv.time_lt, hT⟩
  have hus : ContDiffOn ℝ ∞ u (slab 0 T) :=
    h.velocity_smooth.mono (fun _ hz ↦ ⟨⟨hz.1.1, hz.1.2.trans_lt hT⟩, hz.2⟩)
  obtain ⟨G, hG, hGb⟩ := CompactComparisonBounds.exists_gradient_bound hv.time_lt hus
    h.support_compact (fun t ht ↦ h.velocity_support t ⟨ht.1, ht.2.trans_lt hT⟩)
  have hf (t : ℝ) : MemLp (fun x ↦ f (t, x)) 2 volume := by
    have hc : HasCompactSupport (fun x ↦ f (t, x)) :=
      HasCompactSupport.intro (h.force_support.1.isCompact.image continuous_snd)
        fun x hx ↦ image_eq_zero_of_notMem_tsupport fun hz ↦ hx ⟨(t, x), hz, rfl⟩
    exact (h.force_smooth.continuous.comp
      (continuous_const.prodMk continuous_id)).memLp_of_hasCompactSupport hc
  apply strong_unique hν.le hu hv (fun t _ ↦ hf t) (spatialDerivative u) hG
  · intro t ht
    exact ((hus.contDiff_prodMk_right (Ioo_subset_Icc_self ht)).continuous_fderiv
      (by simp)).aestronglyMeasurable
  · exact fun t ht ↦ hGb t (Ioo_subset_Icc_self ht)
  · intro t _
    filter_upwards with x z
    change spatialDerivative u t x z =
      ∑ i : Fin 3, z i • H3Compact.partialField i u (t, x)
    unfold spatialDerivative
    conv_lhs => rw [← NavierStokes.PeriodicUniqueness.sum_coordinates z]
    simp only [map_sum, map_smul]
    rfl
  · intro x
    rw [h.zero_initial_velocity, hvzero]

end NavierStokesR3.H3Comparison
