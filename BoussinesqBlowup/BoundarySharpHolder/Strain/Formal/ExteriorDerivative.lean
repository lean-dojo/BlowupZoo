import BoussinesqBlowup.BoundarySharpHolder.Strain.Formal.LocalizedHessian
import Upstream.PDEAtlas.Elliptic.HalfPlane.FoldedPole
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# The exterior derivative of the physical cutoff error

## Motivation
Can one remove a radial stream cutoff before estimating the interior strain?

## The idea
Subtract the actual source from the full negative Laplacian of the cutoff stream. The difference
vanishes inside the disk and gives zero corrected velocity outside. Differentiate this last
integral near the evaluation point, using a common integrable bound for the Hessian difference.

## Main results
* `IsHalfPlaneStream.cutoff_sub_source_exterior_hessian` (all): the exterior correction vanishes.

## Relations
Uses `IsHalfPlaneStream.strainFreeVelocity_eq_integral_of_elliptic` and
`exists_uniform_elliptic_hessian_tail_majorant`.

## What stays open
This separated integral contains no pole and says nothing about a wall limit.
-/

noncomputable section

open MeasureTheory Set Metric Filter Topology GreenFunction
open IncompressibleFlow PotentialTheory.Planar
open PDE.Common SobolevSpace SobolevSpace.Approximation

namespace Boussinesq.BoundaryBlowup

/-- The full cutoff source minus the actual source gives zero exterior corrected velocity.
The two velocities agree in the disk and the source difference vanishes there. -/
theorem IsHalfPlaneStream.cutoff_sub_source_exterior {ω ψ : ℝ^2 → ℝ}
    (hψ : IsHalfPlaneStream ω ψ) (hω : weightedNorm ω ellipticWeight < ⊤)
    {R : ℝ} {x : ℝ^2} (hin : ‖x‖ < R) (hx : 0 ≤ x 1)
    {f : VelocityComponent} (hf : f = .u ∨ f = .v) :
    let E := quadrant ∩ (ball 0 R)ᶜ
    let K := fun y ↦ (-PDE.laplacian (radialCutoff R * ψ) y - ω y) * originCorrectedKernel f x y
    IntegrableOn K E ∧ ∫ y in E, K y = 0 := by
  intro E K
  have hR := (norm_nonneg x).trans_lt hin
  obtain ⟨hi, hv⟩ := hψ.strainFreeVelocity_eq_cutoffIntegral hω hin hx hf
  have hi' := hψ.integrableOn_mul_originCorrectedKernel hω hx hf
  have hv' := hψ.strainFreeVelocity_eq_integral_of_elliptic hω hx hf
  have hiK : IntegrableOn K quadrant := by simpa only [K, sub_mul, Pi.sub_def] using hi.sub hi'
  refine ⟨hiK.mono_set inter_subset_left, ?_⟩
  have hzero : ∫ y in quadrant, K y = 0 := by
    simp only [K, sub_mul, integral_sub hi hi', ← hv, ← hv', sub_self]
  have hlocal : ∫ y in quadrant ∩ ball 0 R, K y = 0 := by
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro y hy
    have he : radialCutoff R * ψ =ᶠ[𝓝 y] ψ := by
      filter_upwards [isOpen_ball.mem_nhds hy.2] with z hz
      rw [Pi.mul_apply, radialCutoff_eq_one hR (by simpa using ball_subset_closedBall hz), one_mul]
    simp [K, EuclideanLaplacian.laplacian_congr_nhds he, hψ.poisson y hy.1.2]
  have h := integral_inter_add_sdiff (μ := volume) (s := quadrant) (t := ball 0 R)
    measurableSet_ball hiK
  simpa only [hlocal, zero_add, hzero, sdiff_eq, E] using h

/-- The derivative in the evaluation point includes the folded Hessian at the origin
with a minus sign; the source is not differentiated. -/
theorem hasDerivAt_originCorrectedGradient_line (i j : Fin 2) (x : ℝ^2) {y : ℝ^2}
    (hy : y ∈ quadrant) (t : ℝ) (hfar : ‖x + t • EuclideanSpace.single i 1‖ < ‖y‖) :
    let p := fun s : ℝ ↦ x + s • EuclideanSpace.single i 1
    HasDerivAt (fun s ↦ if j = 0 then originCorrectedKernel .v (p s) y else
      -originCorrectedKernel .u (p s) y)
      ((symmetrizedKernel (hessianKernel i j) (p t) y -
        symmetrizedKernel (hessianKernel i j) 0 y) / Real.pi) t := by
  intro p
  have hg := hasDerivAt_symmetrizedGradient_line i j x y t hfar
  let k : Fin 2 := if j = 0 then 1 else 0
  have hp := ((hasDerivAt_id t).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add x
  have hc := (EuclideanSpace.proj k : ℝ^2 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t hp
  let coeff := 4 / Real.pi * strainKernel y
  have hc' : HasDerivAt (fun s ↦ (p s) k * coeff)
      ((EuclideanSpace.single i (1 : ℝ)) k * coeff) t := by
    simpa [Function.comp_def, p] using hc.mul_const coeff
  have hr : (fun s ↦ if j = 0 then originCorrectedKernel .v (p s) y else
      -originCorrectedKernel .u (p s) y) = fun s ↦ symmetrizedKernel (gradientKernel j) (p s) y -
        (p s) k * coeff := by
    funext s
    fin_cases j <;> simp [originCorrectedKernel, truncatedStrainKernel, velocityKernel,
      symmetrizedKernel, originCoefficient, hy.1.le.trans (le_max_left ..), k, coeff]; ring
  rw [hr, symmetrizedHessian_zero]
  have he : (symmetrizedKernel (hessianKernel i j) (p t) y -
      (if i = j then 0 else 4 * (y 0 * y 1 / ‖y‖ ^ 4))) / Real.pi =
      symmetrizedKernel (hessianKernel i j) (p t) y / Real.pi -
        (EuclideanSpace.single i (1 : ℝ)) k * coeff := by
    fin_cases i <;> fin_cases j <;> simp [k, coeff, strainKernel, EuclideanSpace.single] <;> ring
  rw [he]
  simpa only [p, Pi.sub_def] using hg.sub hc'

/-- Differentiating the exterior velocity identity at an interior point gives an absolutely
integrable Hessian difference of integral zero, without a vorticity decay assumption. -/
theorem IsHalfPlaneStream.cutoff_sub_source_exterior_hessian {ω ψ : ℝ^2 → ℝ}
    (hψ : IsHalfPlaneStream ω ψ) (hω : weightedNorm ω ellipticWeight < ⊤)
    {R : ℝ} {x : ℝ^2} (hin : 4 * ‖x‖ < R) (hx : x ∈ upperHalfPlane) (i j : Fin 2) :
    let E := quadrant ∩ (ball 0 R)ᶜ
    let D := fun y ↦ (-PDE.laplacian (radialCutoff R * ψ) y - ω y) *
      ((symmetrizedKernel (hessianKernel i j) x y -
        symmetrizedKernel (hessianKernel i j) 0 y) / Real.pi)
    IntegrableOn D E ∧ ∫ y in E, D y = 0 := by
  intro E D
  have hR : 0 < R := by linarith [norm_nonneg x]
  let L := R / 4
  have hL : 0 < L := by dsimp [L]; positivity
  have h4 : 4 * L = R := by dsimp [L]; ring
  let p (t : ℝ) := x + t • EuclideanSpace.single i 1
  let U := p ⁻¹' (ball 0 L ∩ HalfSpace.upper 2)
  have hp : Continuous p := by dsimp [p]; fun_prop
  have hU : U ∈ 𝓝 0 := by
    apply ((isOpen_ball.inter (HalfSpace.isOpen_upper 2)).preimage hp).mem_nhds
    simpa [p, L] using And.intro (show ‖x‖ < R/4 by linarith) (show x ∈ HalfSpace.upper 2 from hx)
  have hU' : ∀ᶠ t in 𝓝 0, t ∈ U := hU
  have hinU {t : ℝ} (ht : t ∈ U) : ‖p t‖ < L ∧ 0 < (p t) 1 := by
    exact ⟨by simpa using ht.1, ht.2⟩
  let W (y : ℝ^2) := -PDE.laplacian (radialCutoff R * ψ) y - ω y
  let V (t : ℝ) (y : ℝ^2) := W y * (if j = 0 then originCorrectedKernel .v (p t) y
    else -originCorrectedKernel .u (p t) y)
  let H (z y : ℝ^2) :=
    symmetrizedKernel (hessianKernel i j) z y - symmetrizedKernel (hessianKernel i j) 0 y
  let T (t : ℝ) (y : ℝ^2) := W y * (H (p t) y / Real.pi)
  have hv {t : ℝ} (ht : t ∈ U) : IntegrableOn (V t) E ∧ ∫ y in E, V t y = 0 := by
    obtain ⟨hz, hw⟩ := hinU ht
    have hz' : ‖p t‖ < R := by linarith
    by_cases hj : j = 0
    · simpa only [V, W, ite_eq_left hj] using
        hψ.cutoff_sub_source_exterior hω hz' hw.le (Or.inr rfl)
    · obtain ⟨hi, he⟩ := hψ.cutoff_sub_source_exterior hω hz' hw.le (Or.inl rfl)
      simp only [V, ite_eq_right hj, mul_neg, integral_neg]
      exact ⟨hi.neg, (congrArg Neg.neg he).trans neg_zero⟩
  obtain ⟨A, hA, hc, _, he, _⟩ := hψ.exists_cutoff_source_and_jet hω hR
  have hiA : Integrable A := hA.integrable_of_hasCompactSupport hc
  have hm : MeasurableSet E := isOpen_quadrant.measurableSet.inter measurableSet_ball.compl
  have hmem := ae_restrict_mem (μ := volume) hm
  have hAE : ∀ᵐ y ∂volume.restrict E, A y - ω y = W y := by
    filter_upwards [hmem] with y hy using congrArg (· - ω y) (he hy.1.2)
  have hW : AEStronglyMeasurable W (volume.restrict E) :=
    ((hA.aestronglyMeasurable.sub ((hψ.continuousOn_source.aestronglyMeasurable
      isOpen_quadrant.measurableSet).mono_measure
        (Measure.restrict_mono_set _ inter_subset_left))).congr hAE)
  have hmH (z : ℝ^2) : Measurable (H z) := by
    have refl (k : Fin 2) := (PDE.Common.contDiff_coordinateReflection k 0).continuous.measurable
    have hk := measurable_hessianKernel i j
    unfold H symmetrizedKernel
    fun_prop (disch := assumption)
  obtain ⟨B, hb, hb'⟩ := exists_uniform_elliptic_hessian_tail_majorant hω hL
  have hbE : IntegrableOn B E := hb.mono_set (by rw [h4]; exact inter_subset_right)
  let C := 8 * Real.pi * L / R ^ 3
  let bound (y : ℝ^2) := (|A y| * C + B y) / Real.pi
  have hib : IntegrableOn bound E := ((hiA.abs.mul_const C).integrableOn.add hbE).div_const _
  have htbound : ∀ᵐ y ∂volume.restrict E, ∀ t ∈ U, ‖T t y‖ ≤ bound y := by
    filter_upwards [hmem, hAE] with y hy hey
    intro t ht
    have hz := (hinU ht).1.le
    have hrY : R ≤ ‖y‖ := by simpa using hy.2
    have hfar : 4 * L ≤ ‖y‖ := h4 ▸ hrY
    have hk := abs_symmetrizedKernel_hessianKernel_sub_le i j (b := 0)
      (ne_zero_of_mem_quadrant hy.1)
      (by linarith : 4 * ‖p t‖ ≤ ‖y‖) (by simp)
    rw [sub_zero] at hk
    have hk' : |H (p t) y| ≤ C := hk.trans (by dsimp [C]; gcongr)
    have htω := hb' (p t) hz i j y hy.1 hfar
    change |ω y * H (p t) y| ≤ B y at htω
    change |W y * (H (p t) y / Real.pi)| ≤ _
    rw [← hey, ← mul_div_assoc, sub_mul, abs_div, abs_of_pos Real.pi_pos]
    exact div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add
      (by rw [abs_mul]; gcongr) htω)) Real.pi_pos.le
  have hder : ∀ᵐ y ∂volume.restrict E, ∀ t ∈ U, HasDerivAt (V · y) (T t y) t := by
    filter_upwards [hmem] with y hy
    intro t ht
    have hz := (hinU ht).1
    have hrY : R ≤ ‖y‖ := by simpa using hy.2
    exact (hasDerivAt_originCorrectedGradient_line i j x hy.1 t (by linarith)).const_mul (W y)
  obtain ⟨hit, hdt⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le hU
    (hU'.mono fun _ ht ↦ (hv ht).1.aestronglyMeasurable) (hv (mem_of_mem_nhds hU)).1
    (hW.mul ((hmH (p 0)).div_const Real.pi).aestronglyMeasurable) htbound hib hder
  have hconst : HasDerivAt (fun t ↦ ∫ y in E, V t y) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq (hU'.mono fun _ ht ↦ (hv ht).2)
  simpa only [IntegrableOn, T, H, W, p, zero_smul, add_zero, D] using
    And.intro hit (hdt.unique hconst)

end Boussinesq.BoundaryBlowup
