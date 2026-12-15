import BoussinesqBlowup.Boundary.Stability.ModeErrors
import BoussinesqBlowup.Boundary.Analysis.InitialData

/-!
# Which corrections survive in the physical mode error?

## Motivation
Does the non-polynomial amplitude obstruct interpolation of the Poisson error?

## The idea
The second correction has an exact stream, so its vorticity cancels its stream Laplacian.
Before the stop only the first-corrected computed fields remain. From the stop on the
Poisson error vanishes, although the state itself need not vanish.

## Main results
* `modeError_eq_first_before_stop` (all): the physical error in terms of the computed fields.
* `modeErrorRemainder_eq_zero_after_stop` (all): the corrected physical error vanishes.
* `modeErrorRemainder_eq_sum_of_computed` (family): reconstruction commutes with both jets.

## Relations
Uses `FiniteRankData.numericalStream`, `laplacian_sum_smul` and `mixedDerivAtOrigin_sum_smul`.

## What stays open
These identities do not bound an error or make the numerical stream compactly supported.
-/

open PDE
namespace Boussinesq.BoundaryBlowup

/-- The horizontal jet from the upper half-plane is linear on finite sums of fields that
are continuously differentiable there up to the boundary. -/
theorem xDerivAtOrigin_sum_smul {ι : Type*} (s : Finset ι) (c : ι → ℝ) (f : ι → ℝ^2 → ℝ)
    (hf : ∀ i ∈ s, ContDiffOn ℝ 1 (f i) {x | 0 ≤ x 1}) :
    xDerivAtOrigin (∑ i ∈ s, c i • f i) = ∑ i ∈ s, c i * xDerivAtOrigin (f i) := by
  have hsum : ContDiffOn ℝ 1 (∑ i ∈ s, c i • f i) {x | 0 ≤ x 1} :=
    (ContDiffOn.sum (fun i hi ↦ (hf i hi).const_smul (c i))).congr
      fun x _ ↦ by simp [Finset.sum_apply]
  rw [xDerivAtOrigin_eq_fderivWithin hsum]
  refine (PDE.partialDerivWithin_sum_smul s c f 0
    (isClosed_le continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous)
    (PDE.Analysis.uniqueDiffOn_coordinateHalfSpace 1)
    (fun i hi ↦ (hf i hi).differentiableOn one_ne_zero) 0).trans ?_
  exact Finset.sum_congr rfl fun i hi ↦ congrArg (c i * ·)
    (xDerivAtOrigin_eq_fderivWithin (hf i hi)).symm

namespace FiniteRankData

variable (D : FiniteRankData) (m : D.Mode)

/-- At and after the stop the only surviving vorticity is minus the Laplacian of its
numerical stream: the amplitude itself need not be zero. -/
theorem modeError_eq_zero_after_stop {t : ℝ} (h : D.stoppingTime m ≤ t) :
    D.modeError m t = 0 := by
  have hnum : D.numericalStream m t = fun x ↦ (-D.amplitude m t 0) * modeErrorCorrector x := by
    funext x
    simp [numericalStream, tailStream, not_lt.mpr h]
  funext x
  simp only [modeError, hnum, solution, not_lt.mpr h, ite_false, zero_add, tail, secondCorrection,
    laplacian_const_smul, Pi.zero_apply]
  ring

/-- The physical error before the stop depends on the computed vorticity and stream only,
with each of their first jets subtracted as in Part II (3.41). -/
theorem modeError_eq_first_before_stop {t : ℝ} (h : t < D.stoppingTime m) (x : ℝ^2)
    (hnum : ContDiffAt ℝ 2 (D.computedNumericalStream m t) x) :
    D.modeError m t x = (D.computedRaw m t).omega x + laplacian (D.computedNumericalStream m t) x -
      (xDerivAtOrigin (D.computedRaw m t).omega +
        xDerivAtOrigin (laplacian (D.computedNumericalStream m t))) *
          laplacian streamCorrector x := by
  let a := xDerivAtOrigin (laplacian (D.computedNumericalStream m t))
  have hχ : ContDiffAt ℝ 2 (fun y ↦ a * streamCorrector y) x :=
    (contDiff_const.mul (contDiff_streamCorrector.of_le (by simp))).contDiffAt
  have htail : ContDiffAt ℝ 2 (fun y ↦ (-D.amplitude m t 0) * modeErrorCorrector y) x :=
    (contDiff_const.mul (contDiff_modeErrorCorrector.of_le (by simp))).contDiffAt
  have heq : D.numericalStream m t = fun y ↦ (D.computedNumericalStream m t y -
      a * streamCorrector y) + (-D.amplitude m t 0) * modeErrorCorrector y := by
    funext y
    simp [numericalStream, h, a, tailStream]
  rw [modeError, heq, laplacian_add _ _ x (hnum.sub hχ) htail, laplacian_sub _ _ x hnum hχ]
  simp only [laplacian_const_smul, solution, h, ite_true, PerturbationState.add_omega, Pi.add_apply,
    raw, PerturbationState.firstCorrection, tail, secondCorrection, a]
  ring

/-- Subtracting the mixed jet cannot introduce any Poisson error after the stop. -/
theorem modeErrorRemainder_eq_zero_after_stop {t : ℝ} (h : D.stoppingTime m ≤ t) :
    D.modeErrorRemainder m t = 0 := by
  have hz : mixedDerivAtOrigin 0 = 0 := by
    simpa using (mixedDerivAtOrigin_sum_smul (∅ : Finset Unit) (fun _ ↦ (0 : ℝ))
      (fun _ ↦ 0) (by simp))
  funext x
  simp [modeErrorRemainder, D.modeError_eq_zero_after_stop m h, hz]

/-- A finite reconstruction of the full error commutes with subtraction of its mixed jet. -/
theorem modeErrorRemainder_eq_sum_of_error {n : ℕ} (node c : Fin n → ℝ) {t : ℝ}
    (hreg : ∀ i, ContDiff ℝ 2 (D.modeError m (node i)))
    (he : D.modeError m t = ∑ i, c i • D.modeError m (node i)) :
    D.modeErrorRemainder m t = ∑ i, c i • D.modeErrorRemainder m (node i) := by
  funext x
  simp only [modeErrorRemainder, he,
    mixedDerivAtOrigin_sum_smul _ _ _ (fun i _ ↦ (hreg i).contDiffOn),
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- A common spatial reconstruction of computed vorticity and numerical stream reconstructs
the jet-corrected physical error. Spatial regularity is needed only at the sample times. -/
theorem modeErrorRemainder_eq_sum_of_computed {n : ℕ} (node c : Fin n → ℝ) {t : ℝ}
    (ht : t < D.stoppingTime m) (hn : ∀ i, node i < D.stoppingTime m)
    (hw : ∀ i, ContDiff ℝ 2 (D.computedRaw m (node i)).omega)
    (hp : ∀ i, ContDiff ℝ 4 (D.computedNumericalStream m (node i)))
    (hw_eq : (D.computedRaw m t).omega = ∑ i, c i • (D.computedRaw m (node i)).omega)
    (hp_eq : D.computedNumericalStream m t = ∑ i, c i • D.computedNumericalStream m (node i)) :
    D.modeErrorRemainder m t = ∑ i, c i • D.modeErrorRemainder m (node i) := by
  let Δp := fun i ↦ laplacian (D.computedNumericalStream m (node i))
  have hΔ : ∀ i, ContDiff ℝ 2 (Δp i) := fun i ↦ (hp i).coordinate_laplacian (by norm_num)
  have hpt : ContDiff ℝ 2 (D.computedNumericalStream m t) := by
    rw [hp_eq]; exact contDiff_sum_smul _ _ _ fun i _ ↦ (hp i).of_le (by norm_num)
  have hΔeq : laplacian (D.computedNumericalStream m t) = ∑ i, c i • Δp i := by
    funext x
    rw [hp_eq, laplacian_sum_smul _ _ _ (fun i _ ↦ (hp i).of_le (by norm_num))]
    simp [Finset.sum_apply, Δp]
  have hnode (i) := D.modeError_eq_first_before_stop m (hn i)
  have hnode_eq (i) : D.modeError m (node i) = fun x ↦ (D.computedRaw m (node i)).omega x +
      Δp i x - (xDerivAtOrigin (D.computedRaw m (node i)).omega + xDerivAtOrigin (Δp i)) *
        laplacian streamCorrector x :=
    funext fun x ↦ hnode i x ((hp i).of_le (by norm_num)).contDiffAt
  have he : D.modeError m t = ∑ i, c i • D.modeError m (node i) := by
    funext x
    rw [D.modeError_eq_first_before_stop m ht x hpt.contDiffAt, hw_eq, hΔeq,
      xDerivAtOrigin_sum_smul _ _ _ (fun i _ ↦ ((hw i).of_le (by norm_num)).contDiffOn),
      xDerivAtOrigin_sum_smul _ _ _ (fun i _ ↦ ((hΔ i).of_le (by norm_num)).contDiffOn)]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hnode_eq, Finset.sum_mul,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hreg (i) : ContDiff ℝ 2 (D.modeError m (node i)) := by
    rw [hnode_eq]
    exact ((hw i).add (hΔ i)).sub (contDiff_const.mul
      (contDiff_streamCorrector.coordinate_laplacian (by simp)))
  exact D.modeErrorRemainder_eq_sum_of_error m node c hreg he

end FiniteRankData
end Boussinesq.BoundaryBlowup
