/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.R3.Comparison.Cutoffs
import NavierStokes.R3.Comparison.FiniteEnergy
import NavierStokes.R3.Comparison.Gronwall
import NavierStokes.R3.Energy.Localized.Difference

/-!
# Removing the spatial energy cutoff

For a square-integrable slice, dominated convergence sends the weighted energies
`∫ φ_R⁸ |w|²` to the full energy as `R → ∞`. A continuous slice of zero energy vanishes
everywhere; this is the last step of the comparison in Lemma 10.5.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Lemma 10.5: the limit `R → ∞`.
-/


noncomputable section

open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace NavierStokesR3.WholeSpaceEnergyLimit

open ProblemStatement Comparison ComparisonCutoffs

/-- The weighted energies of a square-integrable field converge to its full energy as `R → ∞`. -/
private theorem integral_weight_tendsto {w : ℝ^3 → ℝ^3} (hw : Continuous w)
    (hi : Integrable (fun x : ℝ^3 ↦ ‖w x‖ ^ 2)) :
    Tendsto (fun R : ℝ ↦ ∫ x : ℝ^3, weight R x * ‖w x‖ ^ 2)
      atTop (𝓝 (l2Sq w)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun x : ℝ^3 ↦ ‖w x‖ ^ 2)
  · exact Filter.Eventually.of_forall fun R ↦
      ((weight_smooth R).continuous.mul (hw.norm.pow 2)).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun R ↦ Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (weight_nonneg R x) (sq_nonneg _))]
      exact mul_le_of_le_one_left (sq_nonneg _) (weight_le_one R x)
  · exact hi
  · exact Filter.Eventually.of_forall fun x ↦ by
      have h := ((cutoff_tendsto_one x).pow 8).mul_const (‖w x‖ ^ 2)
      simpa only [weight, one_pow, one_mul] using h

/-- A continuous square-integrable field of zero energy vanishes. -/
private theorem eq_zero_of_l2Sq_eq_zero {w : ℝ^3 → ℝ^3} (hw : Continuous w)
    (hi : Integrable (fun x : ℝ^3 ↦ ‖w x‖ ^ 2)) (hz : l2Sq w = 0) :
    ∀ x : ℝ^3, w x = 0 := by
  have hae : (fun x : ℝ^3 ↦ ‖w x‖ ^ 2) =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun x ↦ sq_nonneg _) hi).mp hz
  have heq : (fun x : ℝ^3 ↦ ‖w x‖ ^ 2) = (fun _ : ℝ^3 ↦ (0 : ℝ)) :=
    Measure.eq_of_ae_eq hae (hw.norm.pow 2) continuous_const
  intro x
  have hx : ‖w x‖ ^ 2 = 0 := congrFun heq x
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hx)

/-- A bound on weighted integrals, uniform over large radii, forces a
continuous square-integrable field to vanish everywhere. -/
private theorem eq_zero_of_radius_bound {w : ℝ^3 → ℝ^3} (hw : Continuous w)
    (hi : Integrable (fun x : ℝ^3 ↦ ‖w x‖ ^ 2)) {D R₀ : ℝ}
    (hbound : ∀ R : ℝ, max 1 R₀ ≤ R →
      (∫ x : ℝ^3, weight R x * ‖w x‖ ^ 2) ≤ D / R) :
    ∀ x : ℝ^3, w x = 0 := by
  have hlim := integral_weight_tendsto hw hi
  have hz : Tendsto (fun R : ℝ ↦ D / R) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ D) atTop (𝓝 D)).mul
        (tendsto_inv_atTop_zero : Tendsto (fun R : ℝ ↦ R⁻¹) atTop (𝓝 0))
  have hle : l2Sq w ≤ 0 :=
    le_of_tendsto_of_tendsto hlim hz (eventually_atTop.2 ⟨max 1 R₀, hbound⟩)
  exact eq_zero_of_l2Sq_eq_zero hw hi
    (le_antisymm hle (integral_nonneg fun x ↦ sq_nonneg _))

/-- The final scalar and cutoff step of uniqueness. The differential estimate
is an explicit input here; deriving it from the PDE and pressure is separate. -/
theorem eq_zero_of_weighted_rate_bound {w : VelocityField} {T K C R₀ : ℝ}
    (hT : 0 ≤ T) (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hw : ContDiffOn ℝ ∞ w (Comparison.slab 0 T))
    (hi : ∀ t ∈ Icc (0 : ℝ) T, SquareIntegrableAtTime w t)
    (hzero : ∀ x : ℝ^3, w (0, x) = 0)
    (hrate : ∀ R : ℝ, max 1 R₀ ≤ R → ∀ t ∈ Ioo (0 : ℝ) T,
      weightedEnergyRate (weight R) w t ≤ K * weightedEnergy (weight R) w t + C / R) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℝ^3, w (t, x) = 0 := by
  intro t ht
  have hs := hw.contDiff_prodMk_right ht
  apply eq_zero_of_radius_bound hs.continuous (hi t ht)
    (D := C * T * Real.exp (K * T)) (R₀ := R₀)
  intro R hR
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hR)
  have hcont := LocalizedDifferenceEnergy.weightedEnergy_continuousOn
    (weight_smooth R).continuous (weight_hasCompactSupport hRpos) hw
  have hinit : weightedEnergy (weight R) w 0 = 0 := by
    simp [weightedEnergy, hzero]
  exact ComparisonGronwall.le_div_radius_of_deriv_le hT hK hC hRpos hcont hinit
    (fun s hs ↦ LocalizedDifferenceEnergy.weightedEnergy_hasDerivAt
      (weight_smooth R) (weight_hasCompactSupport hRpos) hw hs)
    (hrate R hR) t ht

end NavierStokesR3.WholeSpaceEnergyLimit
