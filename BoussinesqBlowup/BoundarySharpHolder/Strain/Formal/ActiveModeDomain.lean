import BoussinesqBlowup.BoundarySharpHolder.Strain.Formal.ModeDomain
import Upstream.PDEAtlas.Analysis.LinearAlgebra.SelectedSpan

/-!
# Which physical mode slices determine the velocity kernel pairing?

## Motivation
Must the stored functional be identified on every separated generator of an evolved error?

## The idea
Move the observation inside the finite separated sum. The scalar coefficients are integrable
in time, so only its action on actual physical slices matters. Their span has a basis selected
from the slices themselves. Compare the canonical observation with the integral only where the
assembled kernel product is integrable.

## Main results
* `map_modeErrorSum` (family): the observation as a scalar time integral.
* `exists_samples_functional_modeErrorSum_eq_integral` (family): finite comparisons suffice.
* `exists_samples_approx_modeErrorSum_eq` (family): agreement from finite energy at odd slices.

## Relations
Uses `PDE.Analysis.exists_samples_span_eq`, `SeparatedSolution.modeErrorSum_eq` and
`VelocityModeParameters.integralApproximation_functional`.

## What stays open
The times are not identified with mesh times. Agreement at a spanning set of times and the
global velocity remainder estimates are not proved by this criterion.
-/

open MeasureTheory Set
namespace Boussinesq.BoundaryBlowup.FiniteRankData.SeparatedSolution

variable {D : FiniteRankData} (R : D.SeparatedSolution)
    (hreg : ∀ m k j, ContDiff ℝ 3 ((R.field m k).component j))
    (hnum : ∀ m k, ContDiff ℝ 4 (R.numericalStream m k)) {a : D.Mode → ℝ → ℝ} {t : ℝ}
    (ht : 0 ≤ t) (hc : ∀ m, ContinuousOn (a m) (Icc 0 t))

include R hreg hnum ht hc

/-- Observe the mode convolution by observing its physical slices under the time integral.
No continuity of the observation is required because the spatial sum is finite. -/
theorem map_modeErrorSum (L : (ℝ^2 → ℝ) →ₗ[ℝ] ℝ) :
    L (D.modeErrorSum a t) = ∑ m, ∫ s in (0 : ℝ)..t,
      a m s * L (D.modeErrorRemainder m (t - s)) := by
  rw [R.modeErrorSum_eq hreg hnum ht hc]
  simp only [map_sum, map_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp only [R.modeErrorRemainder_eq hreg hnum, map_sum, map_smul, smul_eq_mul, Finset.mul_sum,
    ← mul_assoc, remainderCoeff]
  rw [intervalIntegral.integral_finsetSum fun k _ ↦ (intervalIntegrable_mul_kernel ht
    (R.aestronglyMeasurable_coeff m k t) (R.bounded_coeff m k t) (hc m)).mul_const _]
  simp_rw [intervalIntegral.integral_mul_const]

/-- Slab endpoints do not contribute to the time integral, even when an observation does
not have the same values there. Each mode can have its own countable set of knots. -/
theorem map_modeErrorSum_eq_off_knots (L M : (ℝ^2 → ℝ) →ₗ[ℝ] ℝ) (knots : D.Mode → Set ℝ)
    (hknots : ∀ m, (knots m).Countable) (hrow : ∀ m, ∀ u ∈ Ioo 0 t, u ∉ knots m →
      a m (t - u) ≠ 0 →
      L (D.modeErrorRemainder m u) = M (D.modeErrorRemainder m u)) :
    L (D.modeErrorSum a t) = M (D.modeErrorSum a t) := by
  rw [R.map_modeErrorSum hreg hnum ht hc L, R.map_modeErrorSum hreg hnum ht hc M]
  refine Finset.sum_congr rfl fun m _ ↦ intervalIntegral.integral_congr_ae ?_
  have href := (hknots m).image (fun u ↦ t - u)
  filter_upwards [href.ae_notMem volume, volume.ae_ne t] with s hs hne hmem
  rw [Set.uIoc_of_le ht] at hmem
  by_cases hz : a m s = 0
  · simp only [hz, zero_mul]
  rw [hrow m (t - s) ⟨sub_pos.mpr (lt_of_le_of_ne hmem.2 hne), sub_lt_self _ hmem.1⟩
    (fun h ↦ hs ⟨t - s, h, sub_sub_cancel _ _⟩) (by simpa only [sub_sub_cancel] using hz)]

/-- Agreement on the actual slices at intermediate times gives agreement on the whole
mode error, irrespective of how either observation acts on unused spatial generators. -/
theorem map_modeErrorSum_eq_of_slices (L M : (ℝ^2 → ℝ) →ₗ[ℝ] ℝ)
    (hrow : ∀ m, ∀ s ∈ Ioo 0 t, L (D.modeErrorRemainder m s) = M (D.modeErrorRemainder m s)) :
    L (D.modeErrorSum a t) = M (D.modeErrorSum a t) :=
  R.map_modeErrorSum_eq_off_knots hreg hnum ht hc L M (fun _ ↦ ∅) (fun _ ↦ countable_empty)
    fun m s hs _ _ ↦ hrow m s hs

omit ht hc in
/-- Select positive times that determine any observation on this mode for its entire
evolution. The number of times is bounded by the size of its separated representation. -/
theorem exists_modeError_samples (m : D.Mode) : ∃ n ≤ R.size m, ∃ τ : Fin n → Ioi (0 : ℝ),
    ∀ L M : (ℝ^2 → ℝ) →ₗ[ℝ] ℝ, (∀ k, L (D.modeErrorRemainder m (τ k)) =
      M (D.modeErrorRemainder m (τ k))) → ∀ s ∈ Ioi 0, L (D.modeErrorRemainder m s) =
        M (D.modeErrorRemainder m s) := by
  classical
  let g := fun s : Ioi (0 : ℝ) ↦ D.modeErrorRemainder m s
  have hin : Submodule.span ℝ (Set.range g) ≤
      Submodule.span ℝ (Set.range (R.fieldErrorRemainder m)) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨s, rfl⟩
    dsimp only [g]; rw [R.modeErrorRemainder_eq hreg hnum]
    exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  obtain ⟨n, hn, τ, hspan⟩ := PDE.Analysis.exists_samples_span_eq _ _ hin
  refine ⟨n, by simpa using hn, τ, fun L M h s hs ↦ ?_⟩
  apply LinearMap.eqOn_span (s := Set.range (g ∘ τ))
  · rintro _ ⟨i, rfl⟩; exact h i
  · rw [hspan]; exact Submodule.subset_span ⟨⟨s, hs⟩, rfl⟩

omit ht hc in
/-- One choice of positive sample times per mode suffices for all prescribed kernel rows
and all continuous histories. Only the final pairing is identified with a spatial integral. -/
theorem exists_samples_functional_modeErrorSum_eq_integral :
    ∃ (n : D.Mode → ℕ) (_ : ∀ m, n m ≤ R.size m) (τ : ∀ m, Fin (n m) → Ioi (0 : ℝ)),
      ∀ (p : VelocityModeParameters) (i : Fin p.rank) (L : (ℝ^2 → ℝ) →ₗ[ℝ] ℝ),
      (∀ m k, L (D.modeErrorRemainder m (τ m k)) =
        p.integralApproximation.functional i (D.modeErrorRemainder m (τ m k))) →
      ∀ (a : D.Mode → ℝ → ℝ) (t : ℝ), 0 ≤ t → (∀ m, ContinuousOn (a m) (Icc 0 t)) →
      IntegrableOn (fun y ↦ D.modeErrorSum a t y * p.kernel i y) quadrant →
      L (D.modeErrorSum a t) = ∫ y in quadrant, D.modeErrorSum a t y * p.kernel i y := by
  choose n hn τ hτ using R.exists_modeError_samples hreg hnum
  refine ⟨n, hn, τ, fun p i L hs a t ht hc hi ↦ ?_⟩
  rw [← p.integralApproximation_functional i hi]
  exact R.map_modeErrorSum_eq_of_slices hreg hnum ht hc L _ fun m s h ↦ hτ m _ _ (hs m) s h.1

omit ht hc in
/-- For the stored H3 functional, oddness and finite energy of the selected physical slices
give agreement of the assembled approximations without assuming finite energy of their sum. -/
theorem exists_samples_approx_modeErrorSum_eq :
    ∃ (n : D.Mode → ℕ) (_ : ∀ m, n m ≤ R.size m) (τ : ∀ m, Fin (n m) → Ioi (0 : ℝ)),
      (∀ m k, IsTangentiallyOdd (D.modeErrorRemainder m (τ m k)) ∧
        energy₃ ⟨D.modeErrorRemainder m (τ m k), 0, 0⟩ < ⊤) →
      ∀ {A : VelocityApproximation} {p : VelocityModeParameters}, A.HasModes p →
      ∀ {v : VelocityBudget A}, VelocityCertificates A v →
      ∀ (a : D.Mode → ℝ → ℝ) (t : ℝ), 0 ≤ t → (∀ m, ContinuousOn (a m) (Icc 0 t)) →
      ∀ (f : VelocityComponent) (x : ℝ^2), A.approx (D.modeErrorSum a t) f x =
        p.integralApproximation.approx (D.modeErrorSum a t) f x := by
  choose n hn τ hτ using R.exists_modeError_samples hreg hnum
  refine ⟨n, hn, τ, fun hs A p hm v hV a t ht hc f x ↦ ?_⟩
  let e := finCongr hm.rank_eq
  apply (Finset.sum_congr rfl fun i _ ↦ ?_).trans (e.sum_comp fun j ↦
    p.integralApproximation.functional j (D.modeErrorSum a t) * p.mode j f x)
  rw [hm.mode_eq]
  congr 1
  apply R.map_modeErrorSum_eq_of_slices hreg hnum ht hc
  intro m s h
  apply hτ m _ _ _ s h.1
  intro k
  obtain ⟨ho, he⟩ := hs m k
  have hb := hV.kernel_le i
  rw [hm.kernel_eq] at hb
  rw [hV.functional_eq i _ ho he, hm.kernel_eq]
  exact (p.integralApproximation_functional_of_energy (e i) hb he).symm

end Boussinesq.BoundaryBlowup.FiniteRankData.SeparatedSolution
