import BoussinesqBlowup.BoundarySharpHolder.Strain.Formal.ExteriorDerivative
import BoussinesqBlowup.BoundarySharpHolder.Strain.Formal.KernelFunctional

/-!
# The uncut strain and shear of an elliptic-weighted source

## Motivation
Which principal value represents the differentiated physical velocity when only the elliptic
source norm is finite?

## The idea
Cut off the stream outside four times the observation radius. Fold the compact source formula,
then subtract its integrable origin moment. At every sufficiently small disk size, transfer the
corrected kernel to the actual source by the vanishing exterior derivative.

## Main results
* `IsHalfPlaneStream.foldedHessian_principalValue` (all): uncut interior representation.
* `VelocityModeParameters.tendsto_differentiatedRemainder` (all): the three canonical remainders.

## Relations
Uses `IsHalfPlaneStream.hasPrincipalValueAt_cutoffHessian`, `GreenFunction.folded_principalValue`
and `IsHalfPlaneStream.cutoff_sub_source_exterior_hessian`.

## What stays open
The wall limit and the quantitative strain, shear and far-field table bounds do not follow here.
-/

noncomputable section

open MeasureTheory Set Metric Filter Topology GreenFunction
open IncompressibleFlow PotentialTheory.Planar
open PDE.Common SobolevSpace SobolevSpace.Approximation

namespace Boussinesq.BoundaryBlowup

/-- At every interior point the corrected quadrant principal value for the actual source
gives the Hessian of its stream, with the diagonal contact or the mixed origin strain.
The transfer is exact on every sufficiently small truncation, before taking its limit. -/
theorem IsHalfPlaneStream.foldedHessian_principalValue {ω ψ : ℝ^2 → ℝ}
    (hψ : IsHalfPlaneStream ω ψ) (hω : weightedNorm ω ellipticWeight < ⊤)
    {x : ℝ^2} (hx : x ∈ upperHalfPlane) (i j : Fin 2) :
    let K := fun ε y ↦ symmetrizedKernel (diskTruncatedKernel (hessianKernel i j) ε) x y -
      symmetrizedKernel (hessianKernel i j) 0 y
    (∀ᶠ ε in 𝓝[>] 0, IntegrableOn (fun y ↦ K ε y * ω y) quadrant) ∧
      Tendsto (fun ε ↦ ∫ y in quadrant, K ε y * ω y) (𝓝[>] 0)
        (𝓝 (Real.pi * (PDE.partialDeriv i (PDE.partialDeriv j ψ) x +
          if i = j then ω x / 2 else streamStrain ψ))) := by
  intro K
  let R := 4 * ‖x‖ + 1
  have h4 : 4 * ‖x‖ < R := by dsimp [R]; linarith
  have hin : ‖x‖ < R := by dsimp [R]; linarith [norm_nonneg x]
  have hR := (norm_nonneg x).trans_lt hin
  obtain ⟨F, _, _, ho, heq, hiJ, hs, _⟩ := hψ.exists_cutoff_source_and_jet hω hR
  have hp := hψ.hasPrincipalValueAt_cutoffHessian hx hin i j
  rw [← oddHalfSpaceExtension_congr heq] at hp
  let W := oddHalfSpaceExtension F
  have odd (l : Fin 2) (y : ℝ^2) : W (coordinateReflection l y) = -W y := by
    fin_cases l
    · exact oddHalfSpaceExtension_reflect_zero ho y
    · exact oddHalfSpaceExtension_reflect_one F y
  obtain ⟨hfi, hft⟩ := folded_principalValue odd hp
  let J (y : ℝ^2) := symmetrizedKernel (hessianKernel i j) 0 y * F y
  have hJ : IntegrableOn J quadrant ∧ ∫ y in quadrant, J y =
      if i = j then 0 else -Real.pi * streamStrain ψ := by
    by_cases hij : i = j
    · simp [J, symmetrizedHessian_zero, hij]
    · have he : J = fun y ↦ 4 * (hessianKernel 0 1 y * F y) := by
        funext y; simp [J, symmetrizedHessian_zero, hij, hessianKernel_zero_one, mul_assoc]
      rw [he, ite_eq_right hij, integral_const_mul, hs, mixedCoefficient]
      exact ⟨hiJ.const_mul _, by field_simp; rfl⟩
  let E := quadrant ∩ (ball (0 : ℝ^2) R)ᶜ
  let D (y : ℝ^2) := (-PDE.laplacian (radialCutoff R * ψ) y - ω y) *
    ((symmetrizedKernel (hessianKernel i j) x y -
        symmetrizedKernel (hessianKernel i j) 0 y) / Real.pi)
  obtain ⟨hiD, hzD⟩ := hψ.cutoff_sub_source_exterior_hessian hω h4 hx i j
  have hmE : MeasurableSet E := isOpen_quadrant.measurableSet.inter measurableSet_ball.compl
  let err := E.indicator D
  have hiE : IntegrableOn err quadrant := (hiD.integrable_indicator hmE).integrableOn
  have he0 : ∫ y in quadrant, err y = 0 := by
    rw [show err = E.indicator D from rfl, setIntegral_indicator hmE,
      inter_eq_right.mpr inter_subset_left]
    exact hzD
  let V (ε : ℝ) (y : ℝ^2) := symmetrizedKernel (diskTruncatedKernel (hessianKernel i j) ε) x y * W y
  have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < R - ‖x‖ :=
    eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds (sub_pos.mpr hin))
  have htransfer : ∀ᶠ ε in 𝓝[>] 0, IntegrableOn (fun y ↦ K ε y * ω y) quadrant ∧
      (∫ y in quadrant, V ε y) - (∫ y in quadrant, J y) = ∫ y in quadrant, K ε y * ω y := by
    filter_upwards [hfi, hsmall] with ε hi hε
    have eqn : EqOn (V ε - J - (fun y ↦ err y * Real.pi)) (fun y ↦ K ε y * ω y) quadrant := by
      intro y hy
      simp only [Pi.sub_apply, V, W,
        oddHalfSpaceExtension_eqOn F (show y ∈ HalfSpace.upper 2 from hy.2), J, K]
      by_cases hz : ‖y‖ < R
      · have hyE : y ∉ E := fun hh ↦ (show R ≤ ‖y‖ by simpa using hh.2).not_gt hz
        have hlocal : radialCutoff R * ψ =ᶠ[𝓝 y] ψ := by
          filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hz] with z hz
          rw [Pi.mul_apply, radialCutoff_eq_one hR hz.le, one_mul]
        have hf : F y = ω y := (heq hy.2).trans ((congrArg Neg.neg
          (EuclideanLaplacian.laplacian_congr_nhds hlocal)).trans (hψ.poisson y hy.2))
        simp [err, Set.indicator_of_notMem hyE, hf, sub_mul]
      · have hyE : y ∈ E := ⟨hy, by simpa using not_lt.mp hz⟩
        have hfar : ε < ‖y‖ - ‖x‖ := by linarith [not_lt.mp hz]
        rw [symmetrizedKernel_diskTruncatedKernel_of_far _ hfar,
          show err y = D y from indicator_of_mem hyE _, heq hy.2]
        dsimp [D]; field_simp; ring
    have ht : IntegrableOn (V ε) quadrant := hi
    have hiAll := (ht.sub hJ.1).sub (hiE.mul_const Real.pi)
    refine ⟨hiAll.congr_fun eqn isOpen_quadrant.measurableSet, ?_⟩
    rw [← setIntegral_congr_fun isOpen_quadrant.measurableSet eqn]
    change _ = ∫ y in quadrant, (V ε - J) y - err y * Real.pi
    rw [integral_sub (ht.sub hJ.1) (hiE.mul_const Real.pi),
      integral_mul_const, he0, zero_mul, sub_zero]
    exact (integral_sub ht hJ.1).symm
  refine ⟨htransfer.mono fun _ he ↦ he.1, ?_⟩
  have ht := (hft.sub (tendsto_const_nhds (x := ∫ y in quadrant, J y))).congr'
    (htransfer.mono fun _ he ↦ he.2)
  rw [hJ.2] at ht
  convert ht using 2; split_ifs <;> ring

/-- The canonical differentiated remainder is the limit of a single quadrant row with the mode
kernel subtracted. The diagonal contact has opposite signs for the two physical shears. -/
theorem VelocityModeParameters.tendsto_differentiatedRemainder (p : VelocityModeParameters)
    {ω ψ : ℝ^2 → ℝ} (hψ : IsHalfPlaneStream ω ψ) (hω : weightedNorm ω ellipticWeight < ⊤)
    (hi : ∀ n, IntegrableOn (fun y ↦ ω y * p.kernel n y) quadrant)
    {x : ℝ^2} (hx : x ∈ upperHalfPlane) (i j : Fin 2) (hij : j = 1 ∨ i = 0) :
    let f : VelocityComponent := if j = 0 then .vx else if i = 0 then .ux else .uy
    let sign : ℝ := if j = 0 then 1 else -1
    let K := fun ε y ↦ symmetrizedKernel (diskTruncatedKernel (hessianKernel i j) ε) x y -
      symmetrizedKernel (hessianKernel i j) 0 y
    let row := fun ε y ↦ (sign / Real.pi * K ε y - ∑ n, p.kernel n y * p.mode n f x) * ω y
    let contact := if i = j then sign * (ω x / 2) else 0
    (∀ᶠ ε in 𝓝[>] 0, IntegrableOn (row ε) quadrant) ∧
      Tendsto (fun ε ↦ (∫ y in quadrant, row ε y) - contact) (𝓝[>] 0)
        (𝓝 (p.integralApproximation.remainder ω ψ f x)) := by
  intro f sign K row contact
  obtain ⟨hInt, hLim⟩ := hψ.foldedHessian_principalValue hω hx i j
  let M := fun y ↦ ω y * ∑ n, p.kernel n y * p.mode n f x
  have hM : IntegrableOn M quadrant := p.integrableOn_modeSum hi f x
  have he (ε : ℝ) : row ε = (fun y ↦ sign / Real.pi * (K ε y * ω y)) - M := by
    funext y; dsimp [row, M]; ring
  have hiK : ∀ᶠ ε in 𝓝[>] 0, IntegrableOn (fun y ↦ K ε y * ω y) quadrant := hInt
  refine ⟨hiK.mono (fun ε heps ↦ he ε ▸ (heps.const_mul _).sub hM), ?_⟩
  have hval := (((hLim.const_mul (sign / Real.pi)).sub
    (tendsto_const_nhds (x := ∫ y in quadrant, M y))).sub (tendsto_const_nhds (x := contact)))
  have hEq : ∀ᶠ ε in 𝓝[>] 0, sign / Real.pi * (∫ y in quadrant, K ε y * ω y) -
      (∫ y in quadrant, M y) - contact = (∫ y in quadrant, row ε y) - contact :=
    hiK.mono (fun ε heps ↦ by
      rw [he ε, Pi.sub_def, integral_sub (heps.const_mul _) hM, integral_const_mul])
  have hl := hval.congr' hEq
  convert hl using 2
  rw [VelocityApproximation.remainder, p.integralApproximation_apply hi]
  change strainFreeVelocity ψ f x - (∫ y in quadrant, M y) = _
  fin_cases i <;> fin_cases j <;> simp_all [f, sign, contact, strainFreeVelocity,
    PDE.eqOn_partialDerivWithin_partialDerivWithin isOpen_upperHalfPlane
      Boussinesq.upperHalfPlane_subset_closed _ _ hx] <;> field_simp <;> ring

end Boussinesq.BoundaryBlowup
