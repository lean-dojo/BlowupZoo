module

public import BoussinesqBlowup.Boundary.Stability.ModeErrors
import PDE.FDeriv.Reflection.Coordinate
import PDE.FDeriv.Laplacian.Congruence
import PDE.FDeriv.Laplacian.Regularity

/-!
# The scalar strain compared with the raw spline

## Motivation
Does applying both origin corrections change the discrepancy in the signed strain quadrature?

## The idea
Each correcting stream is compact, odd and Dirichlet. Its strain integral is its stream strain,
which vanishes for the vertically even cubic and for the quartic with zero second jet.

## Main results
* `FiniteRankData.strainDiscrepancy_eq_raw` (all): both raw inputs give the same discrepancy.

## Relations
Uses `IsHalfPlaneStream.streamStrain_eq_of_decay` and feeds `FrozenProfile.numericalResidual`.

## What stays open
Identifying the quadrature of the stored vorticity and its error at the same time and knot.
-/

public noncomputable section

namespace Boussinesq.BoundaryBlowup

open PDE PDE.Common Filter Topology Asymptotics IncompressibleFlow MeasureTheory Set
open scoped ContDiff

/-- Vertical evenness kills the mixed derivative, since the normal derivative vanishes along
the whole wall. -/
theorem mixedDerivAtOrigin_eq_zero_of_even {field : ℝ^2 → ℝ} (reg : ContDiff ℝ 2 field)
    (even : IsEvenUnderCoordinateReflection 1 field) : mixedDerivAtOrigin field = 0 := by
  have wall : VanishesOnCoordinateHyperplane 1 (∂[1] field) := fun _ hx ↦
    even.partialDeriv_eq_zero hx (reg.differentiable (by norm_num) _)
  have zero := VanishesOnCoordinateHyperplane.partialDeriv_eq_zero_of_ne
    (by decide : (0 : Fin 2) ≠ 1) wall (x := 0) (by rfl)
    (((reg.partialDeriv 1 (k := 1) (by norm_num)).differentiable one_ne_zero) 0)
  rw [mixedDerivAtOrigin, originLimit_partialDeriv_partialDeriv reg 0 1]
  exact zero

private theorem compactSource {field : ℝ^2 → ℝ} (reg : ContDiff ℝ 4 field)
    (supp : HasCompactSupport field) (odd : IsTangentiallyOdd field)
    (wall : ∀ x, field (horizontalBoundaryPoint x) = 0) :
    IntegrableOn (fun y ↦ strainKernel y * (-laplacian field y)) quadrant ∧
    strainAtOrigin (fun y ↦ -laplacian field y) = streamStrain field := by
  have smooth : ContDiff ℝ 2 (laplacian field) := reg.coordinate_laplacian (by norm_num)
  have reg₂ : ContDiff ℝ 2 field := reg.of_le (by norm_num)
  obtain ⟨rad, hr, hb⟩ := supp.coordinate_laplacian.isBounded.subset_closedBall_lt 0 (0 : ℝ^2)
  have dec := isDecayingVorticity_of_eq_zero smooth.neg.contDiffOn
    (fun x hx ↦ by simp only [laplacian_coordinateReflection_of_isTangentiallyOdd
      reg₂ odd hx]) hr (fun x _ hx ↦ by
        have hnot : x ∉ tsupport (laplacian field) := fun h ↦ hx.not_ge (by simpa using hb h)
        simp [image_eq_zero_of_notMem_tsupport hnot])
  have stream : IsHalfPlaneStream (fun y ↦ -laplacian field y) field := {
    contDiffOn := reg₂.contDiffOn
    poisson := fun _ _ ↦ rfl
    boundary := wall
    odd := odd
    growth := by
      have ev := hasCompactSupport_iff_eventuallyEq.mp supp
      rw [coclosedCompact_eq_cocompact] at ev
      refine (isLittleO_zero _ _).congr' ?_ EventuallyEq.rfl
      filter_upwards [ev.filter_mono inf_le_left] with y hy
      simpa using hy.symm }
  exact ⟨integrableOn_strainKernel_mul_of_decay dec, (stream.streamStrain_eq_of_decay dec).symm⟩

private theorem cubicSupport : HasCompactSupport streamCorrector := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : ℝ^2)
    (2 * (modeErrorCutoffScale 1 : ℝ))) fun x hx ↦ ?_
  have zero := modeErrorCorrector_eq_zero (x := x) (by simpa using hx)
  by_cases hy : x 1 = 0
  · simp [streamCorrector, hy]
  · have eqn : streamCorrector x * x 1 = 3 * modeErrorCorrector x := by
      simp only [streamCorrector, modeErrorCorrector]; ring
    exact (mul_eq_zero.mp (eqn.trans (by rw [zero, mul_zero]))).resolve_right hy

private theorem cubicStrain : streamStrain streamCorrector = 0 := by
  rw [streamStrain, mixedDerivAtOrigin_eq_zero_of_even (contDiff_streamCorrector.of_le (by simp)),
    neg_zero]
  intro x
  simp [streamCorrector, modeErrorCutoff, nearCutoff, coordinateReflection_apply_same]

/-- Before the stop the scalar Poisson discrepancy uses the raw vorticity and the raw numerical
stream. Both mode corrections are strains of compact Dirichlet potentials with zero mixed jet. -/
theorem FiniteRankData.strainDiscrepancy_eq_raw (D : FiniteRankData) {m : D.Mode} {t : ℝ}
    (before : t < D.stoppingTime m)
    (integrable : IntegrableOn (fun y ↦ strainKernel y * (D.solution m t).omega y) quadrant)
    (regular : ContDiffOn ℝ 2 (D.computedNumericalStream m t) {x | 0 ≤ x 1}) :
    strainAtOrigin (D.solution m t).omega - streamStrain (D.numericalStream m t) =
      strainAtOrigin (D.computedRaw m t).omega - streamStrain (D.computedNumericalStream m t) := by
  have odd : IsTangentiallyOdd streamCorrector := fun x _ ↦ by
    simp [streamCorrector, modeErrorCutoff, nearCutoff, coordinateReflection_apply_same]
    ring
  have cub := compactSource (contDiff_streamCorrector.of_le (by simp)) cubicSupport odd
    (fun x ↦ by simp [streamCorrector])
  have quart := compactSource (contDiff_modeErrorCorrector.of_le (by simp))
    hasCompactSupport_modeErrorCorrector (fun x _ ↦ modeErrorCorrector_coordinateReflection x)
    modeErrorCorrector_boundary
  let data : Fin 3 → ℝ^2 → ℝ := ![(D.solution m t).omega, -laplacian streamCorrector,
    -laplacian modeErrorCorrector]
  let weights : Fin 3 → ℝ := ![1, -xDerivAtOrigin (D.computedRaw m t).omega, D.amplitude m t 0]
  have rep : (D.computedRaw m t).omega = ∑ i, weights i • data i := by
    funext x
    simp [data, weights, Fin.sum_univ_three, D.solution_eq_of_lt before,
      PerturbationState.firstCorrection, secondCorrection]
    ring
  have raw := strainAtOrigin_sum_smul Finset.univ weights data (fun i _ ↦ by
    fin_cases i
    · exact integrable
    · exact cub.1
    · exact quart.1)
  rw [← rep] at raw
  have zero₃ : strainAtOrigin (-laplacian streamCorrector) = 0 := cub.2.trans cubicStrain
  have zero₄ : strainAtOrigin (-laplacian modeErrorCorrector) = 0 :=
    quart.2.trans streamStrain_modeErrorCorrector
  have same : strainAtOrigin (D.computedRaw m t).omega = strainAtOrigin (D.solution m t).omega := by
    simpa [data, weights, Fin.sum_univ_three, zero₃, zero₄] using raw
  let streams : Fin 3 → ℝ^2 → ℝ := ![D.computedNumericalStream m t, streamCorrector,
    modeErrorCorrector]
  let scale : Fin 3 → ℝ := ![1, -xDerivAtOrigin (laplacian (D.computedNumericalStream m t)),
    -D.amplitude m t 0]
  have num : D.numericalStream m t = ∑ i, scale i • streams i := by
    funext x
    simp [FiniteRankData.numericalStream, FiniteRankData.tailStream, before, scale, streams,
      Fin.sum_univ_three]
    ring
  rw [num, streamStrain_sum_smul _ _ _ (fun i _ ↦ by
    fin_cases i
    · exact regular
    · exact (contDiff_streamCorrector.of_le (by simp)).contDiffOn
    · exact (contDiff_modeErrorCorrector.of_le (by simp)).contDiffOn), same]
  simp [scale, streams, Fin.sum_univ_three, cubicStrain, streamStrain_modeErrorCorrector]

end Boussinesq.BoundaryBlowup
