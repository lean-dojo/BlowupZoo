import BoussinesqBlowup.BoundarySharpHolder.Strain.Formal.ActiveModeDomain
import BoussinesqBlowup.BoundarySharpHolder.Strain.Formal.StoppedPoisson
import Upstream.PDEAtlas.Analysis.Approximation.PolynomialSlices

/-!
# Observing the evolved Poisson error at prescribed interior times

## Motivation
Can four chosen times on each cubic slab replace an unspecified spanning set of times?

## The idea
Interpolate the first-corrected vorticity and stream before subtracting the mixed jet. This
recovers the physical error. It vanishes after the stop, and knots are null in time.

## Main results
* `PolynomialSlab.reconstruct` (family): interpolation of the corrected error.
* `SeparatedSolution.map_modeErrorSum_eq_of_slabs` (family): comparison at prescribed nodes.

## Relations
Uses `modeErrorRemainder_eq_sum_of_error` and `SeparatedSolution.map_modeErrorSum_eq_off_knots`.

## What stays open
The abstract response does not certify where its computed fields are cubic, or that the stored
functional agrees with the kernel on the selected physical errors.
-/

open Set PDE
namespace Boussinesq.BoundaryBlowup.FiniteRankData

variable {D : FiniteRankData} {m : D.Mode} {n : ℕ}

/-- Remove the second correction of (3.34) from the total numerical stream. -/
noncomputable def stoppedFirstStream (D : FiniteRankData) (m : D.Mode) (t : ℝ) (x : ℝ^2) : ℝ :=
  D.numericalStream m t x + D.amplitude m t 0 * modeErrorCorrector x

/-- The active part is the first-corrected numerical stream of (3.14), before the stop. -/
theorem stoppedFirstStream_before_stop {t : ℝ} (ht : t < D.stoppingTime m) (x : ℝ^2) :
    D.stoppedFirstStream m t x = D.computedNumericalStream m t x -
      xDerivAtOrigin (laplacian (D.computedNumericalStream m t)) * streamCorrector x := by
  simp [stoppedFirstStream, numericalStream, tailStream, ht]

/-- The separated total fields already give the regularity of the physical error and of
the first-corrected numerical stream. Before the stop the error is exactly `W + ΔQ`. -/
theorem SeparatedSolution.firstSlice (R : D.SeparatedSolution)
    (hw : ∀ k, ContDiff ℝ 2 (R.field m k).omega)
    (hp : ∀ k, ContDiff ℝ 4 (R.numericalStream m k)) {t : ℝ} (ht : t < D.stoppingTime m) :
    ContDiff ℝ 2 (D.modeError m t) ∧ ContDiff ℝ 4 (D.stoppedFirstStream m t) ∧
      D.modeError m t = fun x ↦ (D.raw m t).omega x + laplacian (D.stoppedFirstStream m t) x := by
  have hω : ContDiff ℝ 2 (D.solution m t).omega := by
    rw [R.solution_eq, PerturbationState.sum_omega]
    exact contDiff_sum_smul _ _ _ fun k _ ↦ hw k
  have hΦ : ContDiff ℝ 4 (D.numericalStream m t) := by
    rw [R.numericalStream_eq]; exact contDiff_sum_smul _ _ _ fun k _ ↦ hp k
  have htail : ContDiff ℝ 4 (fun x ↦ D.amplitude m t 0 * modeErrorCorrector x) :=
    contDiff_const.mul (contDiff_modeErrorCorrector.of_le (by simp))
  refine ⟨hω.add (hΦ.coordinate_laplacian (by norm_num)), hΦ.add htail, funext fun x ↦ ?_⟩
  unfold stoppedFirstStream
  rw [laplacian_add _ _ x ((hΦ.of_le (by norm_num)).contDiffAt)
    ((htail.of_le (by norm_num)).contDiffAt), laplacian_const_smul]
  simp only [modeError, solution, ht, ite_true, PerturbationState.add_omega, Pi.add_apply,
    tail, secondCorrection]
  ring

/-- A pre-stop set with prescribed nodes for the two first-corrected spatial fields.
For a three-step cubic slab one takes `n = 4`; knots need not be in the set. -/
structure PolynomialSlab (D : FiniteRankData) (m : D.Mode) (n : ℕ) where
  times : Set ℝ
  active : times ⊆ Ioo 0 (D.stoppingTime m)
  node : Fin n → ℝ
  distinct : Function.Injective node
  inside : ∀ i, node i ∈ times
  vorticity : ∀ x, ∃ p : Polynomial ℝ, p.degree < n ∧
    ∀ t ∈ times, (D.raw m t).omega x = p.eval t
  stream : ∀ x, ∃ p : Polynomial ℝ, p.degree < n ∧
    ∀ t ∈ times, D.stoppedFirstStream m t x = p.eval t

/-- At every time on the slab, the nodal physical errors reconstruct the corrected error.
No polynomial representation for the second correction amplitude is needed. -/
theorem PolynomialSlab.reconstruct (S : D.PolynomialSlab m n) (R : D.SeparatedSolution)
    (hw : ∀ k, ContDiff ℝ 2 (R.field m k).omega) (hp : ∀ k, ContDiff ℝ 4 (R.numericalStream m k))
    {t : ℝ} (ht : t ∈ S.times) :
    D.modeErrorRemainder m t = ∑ i, (Lagrange.basis Finset.univ S.node i).eval t •
      D.modeErrorRemainder m (S.node i) := by
  have hn (i) := R.firstSlice hw hp (S.active (S.inside i)).2
  apply D.modeErrorRemainder_eq_sum_of_error m S.node _ (fun i ↦ (hn i).1)
  rw [(R.firstSlice hw hp (S.active ht).2).2.2,
    PDE.Analysis.eq_sum_smul_samples_of_polynomial _ _ S.distinct S.inside S.vorticity ht,
    PDE.Analysis.eq_sum_smul_samples_of_polynomial _ _ S.distinct S.inside S.stream ht]
  funext x
  simp only [laplacian_sum_smul _ _ _ (fun i _ ↦ (hn i).2.1.of_le (by norm_num)),
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← Finset.sum_add_distrib, (hn _).2.2, mul_add]

/-- To identify two observations of the assembled error, compare them only at the nodes of
the slabs of modes with nonzero history. The nodes do not depend on the history. -/
theorem SeparatedSolution.map_modeErrorSum_eq_of_slabs (R : D.SeparatedSolution)
    (hreg : ∀ m k j, ContDiff ℝ 3 ((R.field m k).component j))
    (hnum : ∀ m k, ContDiff ℝ 4 (R.numericalStream m k))
    {count : D.Mode → ℕ} (slab : ∀ m, Fin (count m) → D.PolynomialSlab m n)
    (knots : D.Mode → Set ℝ) (hknots : ∀ m, (knots m).Countable)
    (cover : ∀ m, ∀ u ∈ Ioo 0 (D.stoppingTime m), u ∉ knots m → ∃ j, u ∈ (slab m j).times)
    (L M : (ℝ^2 → ℝ) →ₗ[ℝ] ℝ) {a : D.Mode → ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hnodes : ∀ m, (∃ s ∈ Ioo 0 t, a m s ≠ 0) → ∀ j i,
      L (D.modeErrorRemainder m ((slab m j).node i)) = M (D.modeErrorRemainder m
        ((slab m j).node i)))
    (hc : ∀ m, ContinuousOn (a m) (Icc 0 t)) :
    L (D.modeErrorSum a t) = M (D.modeErrorSum a t) := by
  apply R.map_modeErrorSum_eq_off_knots hreg hnum ht hc L M knots hknots
  intro m u hu hk hne
  have hrow := hnodes m ⟨t - u, ⟨sub_pos.mpr hu.2, sub_lt_self _ hu.1⟩, hne⟩
  by_cases ha : u < D.stoppingTime m
  · obtain ⟨j, hj⟩ := cover m u ⟨hu.1, ha⟩ hk
    rw [(slab m j).reconstruct R (fun k ↦ (hreg m k 0).of_le (by norm_num)) (hnum m) hj]
    simp only [map_sum, map_smul, hrow]
  · rw [D.modeErrorRemainder_eq_zero_after_stop m (le_of_not_gt ha), map_zero, map_zero]

end Boussinesq.BoundaryBlowup.FiniteRankData
