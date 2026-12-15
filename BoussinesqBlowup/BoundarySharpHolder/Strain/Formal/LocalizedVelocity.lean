import BoussinesqBlowup.BoundarySharpHolder.Strain.Formal.CompactVelocity
import BoussinesqBlowup.BoundarySharpHolder.Strain.Formal.EllipticPairing
import BoussinesqBlowup.BoundarySharpHolder.Strain.Formal.ShiftedTail
import Upstream.PDEAtlas.Elliptic.HalfPlane.CompactSource
import PDE.Spaces.Sobolev.Approximation.Mollification.SobolevApproximation.RadialCutoff
import PDE.FDeriv.Laplacian.Congruence

/-!
# A single integral for the actual velocity inside a cutoff

## Motivation
Can the compact Green formula be applied to an actual stream without assuming a decaying source?

## The idea
Cut off the stream, not the source, outside the evaluation point and the origin. Its continuous
compact source representative satisfies the two-power bound. Fold the Green derivative onto
the quadrant and subtract the compact jet there before changing the radius.

## Main results
* `IsHalfPlaneStream.exists_cutoff_source_and_jet` (all): a single source gives the
  compact mixed moment and both velocities inside the cutoff.
* `IsHalfPlaneStream.strainFreeVelocity_eq_cutoffIntegral` (all elliptic-weighted sources):
  the actual two velocity components inside each cutoff, including on the wall.

## Relations
Uses `strainFreeVelocity_eq_of_compact`, `GreenFunction.exists_compact_odd_source_of_local_power`
and `abs_le_elliptic_radial_bounds`.

## What stays open
For the shell and its limit see `IsHalfPlaneStream.strainFreeVelocity_eq_integral_of_elliptic`.
-/

noncomputable section

open MeasureTheory Filter Topology Set Metric IncompressibleFlow GreenFunction
open PotentialTheory.Planar
open PDE.Common SobolevSpace SobolevSpace.Approximation

namespace Boussinesq.BoundaryBlowup

/-- The compact jet and the folded velocity can be combined before taking absolute values.
The source representative need only agree with the physical source in the open half-plane. -/
private theorem compact_velocity_integral {u F : ℝ^2 → ℝ}
    (hu : ContDiffOn ℝ 2 u (closure (HalfSpace.upper 2))) (hc : HasCompactSupport u)
    (hb : ∀ z ∈ HalfSpace.boundary 2, u z = 0)
    (heq : EqOn F (fun y ↦ -PDE.laplacian u y) (HalfSpace.upper 2))
    (hF : Continuous F) (hFc : HasCompactSupport F) (ho : IsTangentiallyOdd F)
    {a b M : ℝ} (ha : 0 < a) (hbpos : 0 < b)
    (hM : ∀ y : ℝ^2, 0 < y 1 → |F y| * (‖y‖ ^ (-a) + ‖y‖ ^ b) ≤ M)
    {f : VelocityComponent} (hf : f = .u ∨ f = .v) {x : ℝ^2} (hx : 0 ≤ x 1) :
    let src := fun y ↦ -PDE.laplacian u y * originCorrectedKernel f x y
    IntegrableOn src quadrant ∧ strainFreeVelocity u f x = ∫ y in quadrant, src y := by
  have hvel := (strainFreeVelocity_eq_of_compact hu hc hb heq.symm (fun y hy ↦ ho y hy.le)
    ha hbpos hM).2 x hx
  have fold (j : Fin 2) := (partialDeriv_halfSpaceGreenPotential_eq_integral hF hFc j x).symm.trans
    (partialDeriv_halfSpaceGreenPotential_eq_setIntegral hF hFc ho j x)
  rw [fold 0, fold 1] at hvel
  have hH := integrableOn_hessianKernel_mul_of_weighted_le hF ha hbpos hM
  let j : Fin 2 := if f = .u then 1 else 0
  let sgn : ℝ := if f = .u then -1 else 1
  let coeff := originCoefficient f x
  let G := fun y ↦ sgn * (symmetrizedKernel (gradientKernel j) x y * F y)
  let S := fun y ↦ (coeff * (4 / Real.pi)) * (hessianKernel 0 1 y * F y)
  have hG : IntegrableOn G quadrant :=
    (integrableOn_symmetrizedKernel_gradientKernel_of_compact hF hFc ho j x).const_mul sgn
  have hS : IntegrableOn S quadrant := hH.const_mul _
  have eqv : EqOn (fun y ↦ -PDE.laplacian u y * originCorrectedKernel f x y) (G + S) quadrant := by
    intro y hy
    change -PDE.laplacian u y * _ = _
    rw [← (show F y = -PDE.laplacian u y from heq hy.2)]
    simp only [originCorrectedKernel, truncatedStrainKernel,
      ite_eq_left (hy.1.le.trans (le_max_left ..)), G, S, coeff, Pi.add_apply, strainKernel,
      hessianKernel_zero_one]
    rcases hf with rfl | rfl <;> simp [j, sgn, velocityKernel, symmetrizedKernel] <;> ring
  refine ⟨(hG.add hS).congr_fun (fun _ hy ↦ (eqv hy).symm) isOpen_quadrant.measurableSet,
    (Eq.trans ?_ (setIntegral_congr_fun isOpen_quadrant.measurableSet eqv).symm)⟩
  rw [Pi.add_def, integral_add hG hS]
  simp only [G, S, integral_const_mul, mixedCoefficient] at hvel ⊢
  rcases hf with rfl | rfl
  · rw [hvel.1]; simp [j, sgn, coeff, originCoefficient, quadrant, GreenFunction.quadrant]; ring
  · rw [hvel.2]; simp [j, sgn, coeff, originCoefficient, quadrant, GreenFunction.quadrant]; ring

/-- A single compact representative carries both the original origin jet and the velocity of
the uncut stream inside the cutoff. The representative, not the physical vorticity, has an
absolutely convergent uncorrected mixed moment. -/
theorem IsHalfPlaneStream.exists_cutoff_source_and_jet {ω ψ : ℝ^2 → ℝ}
    (hψ : IsHalfPlaneStream ω ψ) (hω : weightedNorm ω ellipticWeight < ⊤)
    {R : ℝ} (hR : 0 < R) :
    ∃ F : ℝ^2 → ℝ, Continuous F ∧ HasCompactSupport F ∧ IsTangentiallyOdd F ∧
      EqOn F (fun y ↦ -PDE.laplacian (radialCutoff R * ψ) y) (HalfSpace.upper 2) ∧
      IntegrableOn (fun y ↦ hessianKernel 0 1 y * F y) quadrant ∧
      streamStrain ψ = -mixedCoefficient F ∧
      ∀ {x : ℝ^2}, ‖x‖ < R → 0 ≤ x 1 → ∀ {f : VelocityComponent}, f = .u ∨ f = .v →
        let src := fun y ↦ -PDE.laplacian (radialCutoff R * ψ) y * originCorrectedKernel f x y
        IntegrableOn src quadrant ∧ strainFreeVelocity ψ f x = ∫ y in quadrant, src y := by
  let u := radialCutoff R * ψ
  have hg {z : ℝ^2} (hz : ‖z‖ < R) : u =ᶠ[𝓝 z] ψ := by
    filter_upwards [isOpen_lt continuous_norm continuous_const |>.mem_nhds hz] with y hy
    exact show radialCutoff R y * ψ y = ψ y by rw [radialCutoff_eq_one hR hy.le, one_mul]
  have h0 := hg (show ‖(0 : ℝ^2)‖ < R by simpa using hR)
  have hreg : ContDiffOn ℝ 2 u {y | 0 ≤ y 1} :=
    ((radialCutoff_contDiff R).of_le (by simp)).contDiffOn.mul hψ.contDiffOn
  have hu := hreg
  rw [← HalfSpace.closure_upper_two] at hu
  have hc : HasCompactSupport u := (radialCutoff_hasCompactSupport hR).mul_right
  have hod (y : ℝ^2) (hy : 0 < y 1) : u (coordinateReflection 0 y) = -u y := by
    simp only [u, Pi.mul_apply, radialCutoff_even R 0 y, hψ.odd y hy.le, mul_neg]
  obtain ⟨F, hF, hFc, heq, hodd, M, hM⟩ := exists_compact_odd_source_of_local_power
    hu hc hod (a := 5/2) (b := 1) (by norm_num) one_pos hR (fun y hy h ↦ by
      rw [EuclideanLaplacian.laplacian_congr_nhds (hg h), hψ.poisson y hy.2]
      exact (abs_le_elliptic_radial_bounds hω hy).1)
  have hb (y : ℝ^2) (hy : y ∈ HalfSpace.boundary 2) : u y = 0 := by
    change y 1 = 0 at hy
    have he : y = horizontalBoundaryPoint (y 0) := by ext i; fin_cases i <;> simp [hy]
    change radialCutoff R y * ψ y = 0
    rw [he, hψ.boundary, mul_zero]
  have hs : streamStrain u = streamStrain ψ := by
    rw [streamStrain_eq_neg_partialDerivWithin hreg,
      streamStrain_eq_neg_partialDerivWithin hψ.contDiffOn,
      (PDE.partialDerivWithin_eventuallyEq 0 (PDE.partialDerivWithin_eventuallyEq 1 h0)).eq_of_nhds]
  refine ⟨F, hF, hFc, hodd, heq, integrableOn_hessianKernel_mul_of_weighted_le hF
    (by norm_num) one_pos hM, hs ▸ (strainFreeVelocity_eq_of_compact hu hc hb heq.symm
      (fun y hy ↦ hodd y hy.le) (by norm_num) one_pos hM).1, ?_⟩
  intro x hin hx f hf
  have hlocal := compact_velocity_integral hu hc hb heq hF hFc hodd (by norm_num) one_pos hM hf hx
  refine ⟨hlocal.1, Eq.trans ?_ hlocal.2⟩
  rcases hf with rfl | rfl <;> simp only [strainFreeVelocity, hs,
    (PDE.partialDerivWithin_eventuallyEq _ (hg hin)).eq_of_nhds]

/-- Every finite elliptic-weighted stream has an exact velocity representation against the
Laplacian of its radial truncation. Both the evaluation point and the origin jet lie inside
the cutoff, so the left side is the actual strain-free velocity, not an approximate solution. -/
theorem IsHalfPlaneStream.strainFreeVelocity_eq_cutoffIntegral {ω ψ : ℝ^2 → ℝ}
    (hψ : IsHalfPlaneStream ω ψ) (hω : weightedNorm ω ellipticWeight < ⊤)
    {R : ℝ} {x : ℝ^2} (hin : ‖x‖ < R) (hx : 0 ≤ x 1)
    {f : VelocityComponent} (hf : f = .u ∨ f = .v) :
    let src := fun y ↦ -PDE.laplacian (radialCutoff R * ψ) y * originCorrectedKernel f x y
    IntegrableOn src quadrant ∧ strainFreeVelocity ψ f x = ∫ y in quadrant, src y := by
  obtain ⟨_, _, _, _, _, _, _, hv⟩ :=
    hψ.exists_cutoff_source_and_jet hω ((norm_nonneg x).trans_lt hin)
  exact hv hin hx hf

end Boussinesq.BoundaryBlowup
