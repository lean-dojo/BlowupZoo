import BoussinesqBlowup.BoundarySharpHolder.Strain.Formal.ShellIntegration
import Upstream.PDEAtlas.Analysis.Integration.KernelFunctional
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Removing the physical velocity cutoff

## Motivation
Is the uncut velocity integral equal to the actual strain-free velocity without source decay?

## The idea
On the shell the stream grows at most quadratically. The corrected kernel and its source
derivative decay as fourth and fifth inverse powers; the cutoff derivatives supply the other
powers. The integrand costs four inverse powers and the area two positive powers.

## Main results
* `IsHalfPlaneStream.exists_cutoffShell_rate` (all streams): a bound for each fixed evaluation.
* `IsHalfPlaneStream.strainFreeVelocity_eq_integral_of_elliptic` (all finite elliptic norms).

## Relations
Combines `velocityShell_eq_integral_stream` with `IsHalfPlaneStream.tendsto_cutoffShell`.

## What stays open
This gives no differentiated singular integral or uniform velocity-remainder inequality.
-/

noncomputable section

open Filter Topology Metric MeasureTheory Set PDE SobolevSpace.Approximation

namespace Boussinesq.BoundaryBlowup

private theorem IsHalfPlaneStream.exists_upper_quadratic {ω ψ : ℝ^2 → ℝ}
    (h : IsHalfPlaneStream ω ψ) :
    ∃ M : ℝ, ∀ y : ℝ^2, M ≤ ‖y‖ → 0 ≤ y 1 → |ψ y| ≤ ‖y‖ ^ 2 := by
  have hg := h.growth.bound (show (0 : ℝ) < 1 by norm_num)
  rw [eventually_inf_principal, ← Metric.cobounded_eq_cocompact, ← comap_norm_atTop,
    eventually_comap, eventually_atTop] at hg
  obtain ⟨M, hM⟩ := hg
  exact ⟨M, fun y hy hu ↦ by simpa [abs_of_nonneg (sq_nonneg ‖y‖)] using hM _ hy y rfl hu⟩

private theorem IsHalfPlaneStream.exists_velocityShell_integrand_bound {ω ψ : ℝ^2 → ℝ}
    (hψ : IsHalfPlaneStream ω ψ) (x : ℝ^2) {f : VelocityComponent} (hf : f = .u ∨ f = .v) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ R : ℝ in atTop, ∀ y ∈ quadrant, ‖y‖ ≤ 2 * R →
      |ψ y * (originCorrectedKernel f x y * laplacian (radialCutoff R) y +
        2 * ∑ i, ∂[i] (originCorrectedKernel f x) y * ∂[i] (radialCutoff R) y)| ≤ B / R ^ 4 := by
  obtain ⟨M, hM⟩ := hψ.exists_upper_quadratic
  obtain ⟨C, hC, hΔ⟩ := exists_abs_laplacian_radialCutoff_le (n := 2)
  choose d hd hdχ using exists_abs_partialDeriv_radialCutoff_le (n := 2)
  let A := 32 / Real.pi * ‖x‖ ^ 3
  let D := 16 / Real.pi * ‖x‖ ^ 3
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hsum : 0 ≤ ∑ i, d i := Finset.sum_nonneg fun i _ ↦ hd i
  have hB : 0 ≤ 4 * (A * C + 2 * D * ∑ i, d i) := by positivity
  refine ⟨_, hB, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop M,
    eventually_ge_atTop (2 * ‖x‖)] with R hR hRM hx y hy htop
  by_cases hin : ‖y‖ < R
  · simp only [laplacian_radialCutoff_eq_zero hR (.inl hin),
      fun i ↦ partialDeriv_radialCutoff_eq_zero i hR (.inl hin), mul_zero,
      Finset.sum_const_zero, add_zero, abs_zero]
    exact div_nonneg hB (by positivity)
  have hlo := le_of_not_gt hin
  have hdist := hx.trans hlo
  have hstream : |ψ y| ≤ (2 * R) ^ 2 := (hM y (hRM.trans hlo) hy.2.le).trans (by gcongr)
  have hk : |originCorrectedKernel f x y| ≤ A / R ^ 4 :=
    (abs_originCorrectedKernel_le hf hy hdist).trans (by dsimp [A]; gcongr)
  obtain ⟨L, hL, hb⟩ := hasFDerivAt_originCorrectedKernel_le hf hy hdist
  have hdk (i : Fin 2) : |∂[i] (originCorrectedKernel f x) y| ≤ D / R ^ 5 := by
    have h := norm_partialDeriv_le_norm_fderiv i (originCorrectedKernel f x) y
    rw [hL.fderiv] at h
    exact (h.trans hb).trans (by dsimp [D]; gcongr)
  rw [abs_mul]
  apply (mul_le_mul hstream (abs_add_le ..) (abs_nonneg _) (sq_nonneg _)).trans
  simp only [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]
  calc _ ≤ (2 * R) ^ 2 * (A / R ^ 4 * (C * R⁻¹ ^ 2) +
        2 * ∑ i, (D / R ^ 5) * (d i * R⁻¹)) := by
          gcongr
          · exact hΔ R hR y
          · apply (Finset.abs_sum_le_sum_abs _ _).trans
            apply Finset.sum_le_sum; intro i _; rw [abs_mul]
            exact mul_le_mul (hdk i) (hdχ i R hR y) (abs_nonneg _) (by positivity)
    _ = _ := by simp only [← Finset.mul_sum, ← Finset.sum_mul]; field_simp; ring

/-- For each evaluation point the signed cutoff error decays at least quadratically in
the radius. Only the stream growth and the two source-kernel bounds enter the estimate. -/
theorem IsHalfPlaneStream.exists_cutoffShell_rate {ω ψ : ℝ^2 → ℝ}
    (hψ : IsHalfPlaneStream ω ψ) (x : ℝ^2) {f : VelocityComponent} (hf : f = .u ∨ f = .v) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ R : ℝ in atTop,
      |∫ y in quadrant, (-laplacian (radialCutoff R * ψ) y - radialCutoff R y * ω y) *
        originCorrectedKernel f x y| ≤ C / R ^ 2 := by
  obtain ⟨B, hB, h⟩ := hψ.exists_velocityShell_integrand_bound x hf
  refine ⟨4 * Real.pi * B, by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop (3 * ‖x‖), h] with R hx hbound
  have hR : 0 < R := by linarith [norm_nonneg x]
  rw [hψ.velocityShell_eq_integral_stream hx hf]
  let disk := closedBall (0 : ℝ^2) (2 * R)
  have harea : volume.real disk = (2 * R) ^ 2 * Real.pi := by
    simp [Measure.real, disk, ENNReal.toReal_ofReal hR.le, ENNReal.toReal_ofReal Real.pi_pos.le]
  have hfit := PDE.Analysis.norm_setIntegral_le_of_vanishes_off (μ := volume)
    (D := disk) isOpen_quadrant.measurableSet measure_closedBall_lt_top
    (div_nonneg hB (by positivity : 0 ≤ R ^ 4)) (F := fun y ↦ ψ y *
      (originCorrectedKernel f x y * laplacian (radialCutoff R) y +
        2 * ∑ i, ∂[i] (originCorrectedKernel f x) y * ∂[i] (radialCutoff R) y))
    (fun y _ hy ↦ by
      have hout : 2 * R < ‖y‖ := by simpa [disk, not_le] using hy
      simp [laplacian_radialCutoff_eq_zero hR (.inr hout),
        fun i ↦ partialDeriv_radialCutoff_eq_zero i hR (.inr hout)])
    (fun y hy ↦ hbound y hy.1 (by simpa [disk] using hy.2))
  apply hfit.trans_eq
  rw [harea]; field_simp; ring

/-- Both physical velocities minus their linear origin strain are the integrals of the
combined kernel on the closed half-plane. The individual raw moments need not converge. -/
theorem IsHalfPlaneStream.strainFreeVelocity_eq_integral_of_elliptic {ω ψ : ℝ^2 → ℝ}
    (hψ : IsHalfPlaneStream ω ψ) (hω : weightedNorm ω ellipticWeight < ⊤)
    {x : ℝ^2} (hx : 0 ≤ x 1) {f : VelocityComponent} (hf : f = .u ∨ f = .v) :
    strainFreeVelocity ψ f x = ∫ y in quadrant, ω y * originCorrectedKernel f x y := by
  obtain ⟨C, _, h⟩ := hψ.exists_cutoffShell_rate x hf
  have lim : Tendsto (fun R : ℝ ↦ C / R ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide))
  exact sub_eq_zero.mp (tendsto_nhds_unique (hψ.tendsto_cutoffShell hω hx hf)
    (squeeze_zero_norm' h lim))

end Boussinesq.BoundaryBlowup
