module

public import BoussinesqBlowup.Boundary.Stability.CoupledTransport.Formal.DiagonalDebit
import BoussinesqBlowup.Boundary.Stability.ProfileTransportBounds
import BoussinesqBlowup.Boundary.Stability.StrainOde
public import BoussinesqBlowup.Boundary.Interfaces.NonlinearTables
import BoussinesqBlowup.Boundary.FiniteRank.LocalResidualOperator
import PDE.FDeriv.PartialDeriv.Slices
import PDE.FDeriv.PartialDeriv.HalfSpaceLimit

/-!
# The uncut strain of the frozen numerical stream

## Motivation
Which bounds on the numerical stream pay for the mismatch between its strain and its two
wall quotients in (D.17)?

## The idea
Integrate the two coordinate curvatures from the walls to the observation point. The
normal velocities vanish at their respective walls, and the endpoint slopes cancel by
incompressibility. Only the variation of the slopes along the two segments remains.

## Main results
* `FrozenProfile.Spec.numerical_strain_sub_wall_secants` (family): a signed first-moment
  identity and a pointwise bound for the frozen transport minus stretching.
* `FrozenProfile.Spec.numerical_strain_mem_wall_cell_sums` (family): signed bounds on nonempty
  clipped cells enclose the mismatch, using a separate partition for each wall.

## Relations
Applies `uncut_strain_sub_wall_secants` and `uncut_frozen_le_doubled_add_wedge` to the
velocity with regularity given by `contDiffOn_streamVelocity`.

## What stays open
The mixed derivative enclosures must cover the two full wall segments. The resulting
price must still fit the retained cell minimum and the integrated origin allowance.
-/

@[expose] public noncomputable section

open Set MeasureTheory PDE IncompressibleFlow Boussinesq

namespace Boussinesq.BoundaryBlowup

/-- For a frozen numerical stream the discrepancy between the diagonal strain and half the
wall-quotient difference equals the difference of two curvature moments. Full-segment caps
therefore bound the unpaid strain in the signed (D.17) integrand. The zero traces and endpoint
divergence follow from the profile specification, not from additional numerical receipts. -/
theorem FrozenProfile.Spec.numerical_strain_sub_wall_secants {P : FrozenProfile} (hP : P.Spec)
    {pt : ℝ^2} (hp : pt ∈ quadrant) :
    let curve := fun axis t ↦ partialDerivWithin axis (P.numericalVelocityDeriv axis axis)
      {z | 0 ≤ z 1} (coordinateLine axis pt t)
    let hor := P.numericalVelocity pt 0 / pt 0
    let ver := P.numericalVelocity pt 1 / pt 1
    let tilt := (pt 0 ^ 2 - pt 1 ^ 2) / ‖pt‖ ^ 2
    let strain := P.numericalVelocityDeriv 0 0 pt
    let debit := strain - (hor - ver) / 2
    (∀ axis, ContinuousOn (curve axis) (Icc 0 (pt axis))) ∧
    debit = (∫ s in 0..pt 0, s * curve 0 s) / (2 * pt 0) -
      (∫ t in 0..pt 1, t * curve 1 t) / (2 * pt 1) ∧
      ∀ {horCap verCap : ℝ}, (∀ (axis : Fin 2) t, t ∈ Icc 0 (pt axis) →
        |curve axis t| ≤ ![horCap, verCap] axis) →
      |debit| ≤ (pt 0 * horCap + pt 1 * verCap) / 4 ∧
      |P.numericalVelocity pt 0 * ∂[0] strainKernel pt +
        P.numericalVelocity pt 1 * ∂[1] strainKernel pt - strain * strainKernel pt| ≤
        (2 * |hor + ver| + 4 * |tilt| * |hor - ver| + (pt 0 * horCap + pt 1 * verCap) / 4 +
          |hor - ver| / 2 * uncutDiagonalExcess tilt) * |strainKernel pt| := by
  let half := {z : ℝ^2 | 0 ≤ z 1}
  have unique : UniqueDiffOn ℝ half := PDE.Analysis.uniqueDiffOn_coordinateHalfSpace 1
  have smooth (axis : Fin 2) : ContDiffOn ℝ 2 (fun z ↦ P.numericalVelocity z axis) half := by
    fin_cases axis
    · exact contDiffOn_streamVelocity hP.numericalStream_regular.contDiffOn .u
    · exact contDiffOn_streamVelocity hP.numericalStream_regular.contDiffOn .v
  have slopeReg (axis : Fin 2) : ContDiffOn ℝ 1 (P.numericalVelocityDeriv axis axis) half :=
    (smooth axis).partialDerivWithin axis unique (by norm_num)
  have curveReg (axis : Fin 2) : ContDiffOn ℝ 0
      (partialDerivWithin axis (P.numericalVelocityDeriv axis axis) half) half :=
    (slopeReg axis).partialDerivWithin axis unique (by norm_num)
  have along (axis : Fin 2) {f : ℝ^2 → ℝ} (hf : ContinuousOn f half) :
      ContinuousOn (f ∘ coordinateLine axis pt) (Icc 0 (pt axis)) := by
    refine hf.comp (contDiff_coordinateLine axis pt).continuous.continuousOn ?_
    intro t ht
    change 0 ≤ coordinateLine axis pt t 1
    fin_cases axis <;> simp [coordinateLine, hp.2.le, ht.1]
  have alongDeriv (axis : Fin 2) {f : ℝ^2 → ℝ} (hf : DifferentiableOn ℝ f half)
      (t : ℝ) (ht : t ∈ Ioo 0 (pt axis)) : HasDerivAt (f ∘ coordinateLine axis pt)
        (partialDerivWithin axis f half (coordinateLine axis pt t)) t := by
    have hq := coordinateLine_mem_quadrant axis hp ht.1
    have nh := FrozenProfile.closedUpperHalfPlane_mem_nhds_of_mem
      (show coordinateLine axis pt t ∈ upperHalfPlane from hq.2)
    rw [PDE.partialDerivWithin_of_mem_nhds axis nh]
    exact hasDerivAt_comp_coordinateLine axis pt t ((hf _ hq.2.le).differentiableAt nh)
  have traces (axis : Fin 2) : P.numericalVelocity (coordinateLine axis pt 0) axis = 0 := by
    fin_cases axis
    · change P.numericalVelocity (coordinateLine 0 pt 0) 0 = 0
      rw [show coordinateLine 0 pt 0 = !₂[0, pt 1] by ext j; fin_cases j <;> simp [coordinateLine]]
      exact hP.numericalVelocity_axis hp.2
    · change P.numericalVelocity (coordinateLine 1 pt 0) 1 = 0
      rw [show coordinateLine 1 pt 0 = !₂[pt 0, 0] by ext j; fin_cases j <;> simp [coordinateLine]]
      apply PDE.partialDerivWithin_eq_zero_of_eqOn_hyperplane (c := (1 : Fin 2))
        (j := 0) (by decide) _ (by simp)
      · exact (hP.numericalStream_regular.contDiffOn.differentiableOn (by norm_num)) _ (by simp)
      · intro z hz
        have repr : z = horizontalBoundaryPoint (z 0) := by
          ext j; fin_cases j <;> simp [horizontalBoundaryPoint, hz]
        exact repr ▸ hP.numericalStream_boundary _
  have incompress := divergence_streamField
    (hP.numericalStream_regular.contDiffOn.of_le (by norm_num)) hp
  rw [← P.numericalVelocity_eq_streamField, divergence, Fin.sum_univ_two] at incompress
  have diag : P.numericalVelocityDeriv 1 1 pt = -P.numericalVelocityDeriv 0 0 pt := by
    simp only [FrozenProfile.numericalVelocityDeriv, PDE.partialDerivWithin_of_mem_nhds _
      (FrozenProfile.closedUpperHalfPlane_mem_nhds_of_mem (show pt ∈ upperHalfPlane from hp.2))]
    linarith only [incompress]
  have alongDiag : P.numericalVelocityDeriv 1 1 (coordinateLine 1 pt (pt 1)) =
      -P.numericalVelocityDeriv 0 0 (coordinateLine 0 pt (pt 0)) := by simpa using diag
  have result := uncut_strain_sub_wall_secants hp.1 hp.2 (traces 0) (traces 1) alongDiag
    (along 0 (smooth 0).continuousOn) (along 0 (slopeReg 0).continuousOn)
    (along 0 (curveReg 0).continuousOn) (along 1 (smooth 1).continuousOn)
    (along 1 (slopeReg 1).continuousOn) (along 1 (curveReg 1).continuousOn)
    (alongDeriv 0 ((smooth 0).differentiableOn (by norm_num)))
    (alongDeriv 0 ((slopeReg 0).differentiableOn (by norm_num)))
    (alongDeriv 1 ((smooth 1).differentiableOn (by norm_num)))
    (alongDeriv 1 ((slopeReg 1).differentiableOn (by norm_num)))
  simp only [Function.comp_apply, coordinateLine_self] at result
  refine ⟨fun axis ↦ along axis (curveReg axis).continuousOn, result.1, ?_⟩
  intro horCap verCap caps
  have estimate := result.2 (horCap := horCap) (verCap := verCap) (caps 0) (caps 1)
  refine ⟨estimate, ?_⟩
  dsimp only
  have hn : pt ≠ 0 := fun he ↦ hp.1.ne' (by simp [he])
  have identity := uncut_transport_sub_stretch_eq hn (P.numericalVelocity pt 0 / pt 0)
    (P.numericalVelocity pt 1 / pt 1) (P.numericalVelocityDeriv 0 0 pt)
  rw [div_mul_cancel₀ _ hp.1.ne', div_mul_cancel₀ _ hp.2.ne'] at identity
  rw [identity, abs_mul, abs_neg]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  exact (uncut_frozen_le_doubled_add_wedge ..).trans
    (add_le_add_left (add_le_add_right estimate _) _)

/-- Signed curvature ranges on the two clipped wall grids enclose the numerical strain
mismatch. Each partial cell pays only its squared-endpoint difference, and the two axes may
use unrelated grids. Neither a global curvature cap nor a bound on the Poisson error is assumed. -/
theorem FrozenProfile.Spec.numerical_strain_mem_wall_cell_sums {P : FrozenProfile} (hP : P.Spec)
    {pt : ℝ^2} (hp : pt ∈ quadrant) (cells : Fin 2 → ℕ) (knots lower upper : Fin 2 → ℕ → ℝ)
    (mono : ∀ axis, Monotone (knots axis)) (start : ∀ axis, knots axis 0 = 0)
    (stop : ∀ axis, pt axis ≤ knots axis (cells axis))
    (bounds : ∀ axis j, j < cells axis → knots axis j < min (knots axis (j + 1)) (pt axis) →
      ∀ t ∈ Icc (knots axis j) (min (knots axis (j + 1)) (pt axis)),
        partialDerivWithin axis (P.numericalVelocityDeriv axis axis) {z | 0 ≤ z 1}
          (coordinateLine axis pt t) ∈ Icc (lower axis j) (upper axis j)) :
    let cut := fun axis j ↦ min (knots axis j) (pt axis)
    let price := fun (bound : Fin 2 → ℕ → ℝ) axis ↦
      (∑ j ∈ Finset.range (cells axis),
        bound axis j * (cut axis (j + 1) ^ 2 - cut axis j ^ 2) / 2) / (2 * pt axis)
    P.numericalVelocityDeriv 0 0 pt -
      (P.numericalVelocity pt 0 / pt 0 - P.numericalVelocity pt 1 / pt 1) / 2 ∈
      Icc (price lower 0 - price upper 1) (price upper 0 - price lower 1) := by
  have result := hP.numerical_strain_sub_wall_secants hp
  have pos (axis : Fin 2) : 0 < pt axis := by
    fin_cases axis
    · exact hp.1
    · exact hp.2
  have leg (axis : Fin 2) := PDE.Analysis.firstMoment_mem_clipped_cell_sums (cells axis)
    (knots axis) (lower axis) (upper axis) (mono axis) (start axis) (pos axis).le (stop axis)
    (result.1 axis) (bounds axis)
  have den (axis : Fin 2) : 0 ≤ 2 * pt axis := mul_nonneg (by norm_num) (pos axis).le
  rw [result.2.1]
  exact ⟨sub_le_sub (div_le_div_of_nonneg_right (leg 0).1 (den 0))
      (div_le_div_of_nonneg_right (leg 1).2 (den 1)),
    sub_le_sub (div_le_div_of_nonneg_right (leg 0).2 (den 0))
      (div_le_div_of_nonneg_right (leg 1).1 (den 1))⟩

end Boussinesq.BoundaryBlowup
