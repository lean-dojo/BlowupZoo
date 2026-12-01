/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.ResidualTrig
public import NavierStokes.Nonuniqueness.Profile.CompactifiedVelocity
public import NavierStokes.Nonuniqueness.Profile.ResidualCoordinates
import PDE.FDeriv.Laplacian.Congruence
import PDE.Analysis.MeasureTheory.Integral.NonnegativeSum
import PDE.CoordinateSystems.Spherical.AxisymmetricIntegration

/-!
# Norm and energy of the compactified residual from the trigonometric tables

At an off-axis direction the frame components of the compactified stationary residual
`(sin β / cos² β) E(s tan β ω)` are the values of the residual tables at `(β, θ)`
(`inner_frame_compactifiedStationaryResidual`): the Cartesian candidate agrees near the point
with the axisymmetric field of its tables, and `CompactifiedTrig.inner_frame_residual` computes
the drift, convection, Laplacian and pressure gradient of that field. Summing the squares gives
the squared norm (`norm_sq_compactifiedStationaryResidual`); at the poles both sides are
continuous functions of the unit vector, and the directions off the axis are dense.

Integrating over the sphere, the axial symmetry gives the factor `2π` and the equatorial
symmetry of the squared tables a factor `2`, so the compactified residual energy is
`4π ∫₀^{π/2} ∫₀^{π/2} (∑_c r_c(β, θ)²) sin θ dθ dβ` (`compactifiedResidualEnergy_eq_quadrant`).
-/

@[expose] public noncomputable section

namespace NavierStokes.SpectralProfile

open PDE.Analysis PDE.Analysis.TrigPoly2 PDE.CoordinateSystems PDE.CoordinateSystems.Spherical Set
open CompactifiedTrig MeasureTheory
open scoped BigOperators RealInnerProductSpace Topology ENNReal

variable {M L : ℕ}

namespace CandidateCoefficients

variable (B : CandidateCoefficients M L)

/-- At an off-axis direction `radialFrame θ φ` the frame components of the compactified
residual are the values of the residual tables. -/
theorem inner_frame_compactifiedStationaryResidual (hs : 0 < B.scale) {β θ : ℝ}
    (hβ : β ∈ Ioo 0 (Real.pi / 2)) (hθ : θ ∈ Ioo 0 Real.pi) (φ : ℝ) (k : Fin 3) :
    ⟪frame θ φ k, B.compactifiedStationaryResidual β (radialFrame θ φ)⟫ =
      (B.residualTrig k).eval β θ := by
  have hx : point (B.scale * Real.tan β) θ φ ∉ symmetryAxis :=
    point_notMem_symmetryAxis (mul_tan_pos hs hβ) hθ φ
  have hu := B.cartesianVelocity_eventuallyEq hx
  have hp := B.cartesianPressure_eventuallyEq hx
  have hE : B.stationaryResidual (point (B.scale * Real.tan β) θ φ) =
      (-(1 / 2) : ℝ) • (field B.scale B.velocityTrig (point (B.scale * Real.tan β) θ φ) +
        fderiv ℝ (field B.scale B.velocityTrig) (point (B.scale * Real.tan β) θ φ)
          (point (B.scale * Real.tan β) θ φ)) +
      PDE.advectiveDerivative (field B.scale B.velocityTrig) (field B.scale B.velocityTrig)
        (point (B.scale * Real.tan β) θ φ) -
      PDE.laplacian (field B.scale B.velocityTrig) (point (B.scale * Real.tan β) θ φ) -
      _root_.gradient (pressureField B.scale B.pressureTrig)
        (point (B.scale * Real.tan β) θ φ) := by
    rw [stationaryResidual_eq_stored_pressure, velocityDrift, PDE.advectiveDerivative,
      PDE.advectiveDerivative, hu.eq_of_nhds, hu.fderiv_eq,
      EuclideanLaplacian.laplacian_congr_nhds hu, hp.gradient_eq]
  rw [compactifiedStationaryResidual,
    show (B.scale * Real.tan β) • radialFrame θ φ = point (B.scale * Real.tan β) θ φ from rfl,
    inner_smul_right, hE, residualTrig,
    ← inner_frame_residual hs hβ hθ φ B.velocityTrig_supported B.pressureTrig (by omega)
      (by omega) k]

/-! ### The norm of the compactified residual -/

/-- The squared norm of the compactified residual at `β ∈ (0, π/2)` and a unit vector `ω` is
the sum of the squared residual tables at `(β, polarAngle ω)`. Off the axis this is the frame
decomposition; at the poles both sides are continuous in `ω`. -/
theorem norm_sq_compactifiedStationaryResidual (hscale : 0 < B.scale) {β : ℝ}
    (hβ : β ∈ Ioo 0 (Real.pi / 2)) (ω : Metric.sphere (0 : ℝ^3) 1) :
    ‖B.compactifiedStationaryResidual β ω‖ ^ 2 =
      ∑ c, ((B.residualTrig c).eval β (polarAngle ω)) ^ 2 := by
  have hoff : ∀ ω : Metric.sphere (0 : ℝ^3) 1, (ω : ℝ^3) ∉ symmetryAxis →
      ‖B.compactifiedStationaryResidual β ω‖ ^ 2 =
        ∑ c, ((B.residualTrig c).eval β (polarAngle ω)) ^ 2 := by
    intro ω hω
    have hω0 := ne_zero_of_notMem_symmetryAxis hω
    have hn : ‖(ω : ℝ^3)‖ = 1 := by simp
    have hrf : (ω : ℝ^3) = radialFrame (polarAngle ω) (azimuthalAngle ω) := by
      have h := point_norm_polarAngle_azimuthalAngle hω0
      rw [hn, point, one_smul] at h
      exact h.symm
    have hθ := polarAngle_mem_Ioo hω
    have hv : B.compactifiedStationaryResidual β ω =
        B.compactifiedStationaryResidual β (radialFrame (polarAngle ω) (azimuthalAngle ω)) := by
      rw [← hrf]
    rw [hv, ← frameVector_inner_frame (polarAngle ω) (azimuthalAngle ω)
      (B.compactifiedStationaryResidual β _), norm_sq_frameVector]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [B.inner_frame_compactifiedStationaryResidual hscale hβ hθ]
  have hpos := mul_tan_pos hscale hβ
  have hL : Continuous fun ω : Metric.sphere (0 : ℝ^3) 1 ↦
      ‖B.compactifiedStationaryResidual β ω‖ ^ 2 := by
    refine continuous_iff_continuousAt.mpr fun ω ↦ ?_
    have hne : (B.scale * Real.tan β) • (ω : ℝ^3) ≠ 0 :=
      smul_ne_zero hpos.ne' (ne_zero_of_mem_unit_sphere ω)
    have hc : Continuous fun ω : Metric.sphere (0 : ℝ^3) 1 ↦ (B.scale * Real.tan β) • (ω : ℝ^3) :=
      by fun_prop
    have h1 : ContinuousAt (fun ω : Metric.sphere (0 : ℝ^3) 1 ↦
        B.stationaryResidual ((B.scale * Real.tan β) • (ω : ℝ^3))) ω :=
      ContinuousAt.comp (g := B.stationaryResidual)
        (f := fun ω : Metric.sphere (0 : ℝ^3) 1 ↦ (B.scale * Real.tan β) • (ω : ℝ^3))
        (B.continuousAt_stationaryResidual hne) hc.continuousAt
    exact ((h1.const_smul (Real.sin β / Real.cos β ^ 2)).norm).pow 2
  have hR : Continuous fun ω : Metric.sphere (0 : ℝ^3) 1 ↦
      ∑ c, ((B.residualTrig c).eval β (polarAngle ω)) ^ 2 := by
    have hpol : Continuous fun ω : Metric.sphere (0 : ℝ^3) 1 ↦ polarAngle ω :=
      continuous_iff_continuousAt.mpr fun ω ↦
        (continuousAt_polarAngle (ne_zero_of_mem_unit_sphere ω)).comp
          continuous_subtype_val.continuousAt
    exact continuous_finsetSum _ fun c _ ↦
      (((B.residualTrig c).continuous_eval_θ β).comp hpol).pow 2
  exact congrFun (Continuous.ext_on dense_sphere_notMem_symmetryAxis hL hR hoff) ω

/-! ### The compactified residual energy over the quadrant -/

/-- The compactified residual energy is `4π` times the integral over the quadrant
`(β, θ) ∈ [0, π/2]²` of the summed squared residual tables against `sin θ`: the azimuthal
integral gives `2π` and the equatorial symmetry of the squared tables another factor `2`. -/
theorem compactifiedResidualEnergy_eq_quadrant (hscale : 0 < B.scale) :
    B.compactifiedResidualEnergy = ENNReal.ofReal (4 * Real.pi *
      ∫ β in (0 : ℝ)..(Real.pi / 2), ∫ θ in (0 : ℝ)..(Real.pi / 2),
        (∑ c, ((B.residualTrig c).eval β θ) ^ 2) * Real.sin θ) := by
  have hFc : Continuous fun p : ℝ × ℝ ↦ ∑ c, ((B.residualTrig c).eval p.1 p.2) ^ 2 :=
    continuous_finsetSum _ fun c _ ↦ (B.residualTrig c).continuous_eval.pow 2
  have hF0 : ∀ β θ, 0 ≤ ∑ c, ((B.residualTrig c).eval β θ) ^ 2 :=
    fun β θ ↦ Finset.sum_nonneg fun c _ ↦ sq_nonneg _
  let H : ℝ → ℝ≥0∞ := fun θ ↦
    ∫⁻ β in Ioo 0 (Real.pi / 2), ENNReal.ofReal (∑ c, ((B.residualTrig c).eval β θ) ^ 2)
  have h1 : ∀ ω : Metric.sphere (0 : ℝ^3) 1,
      ∫⁻ β in Ioo 0 (Real.pi / 2), ENNReal.ofReal (‖B.compactifiedStationaryResidual β ω‖ ^ 2) =
        H (polarAngle ω) := fun ω ↦
    setLIntegral_congr_fun measurableSet_Ioo fun β hβ ↦ by
      rw [B.norm_sq_compactifiedStationaryResidual hscale hβ ω]
  have hsym : ∀ θ, H (Real.pi - θ) = H θ := fun θ ↦ by
    simp only [H, B.sq_eval_residualTrig_pi_sub]
  have h2 : ∫⁻ θ in Ioo 0 (Real.pi / 2), ENNReal.ofReal (Real.sin θ) * H θ =
      ∫⁻ θ in Ioo 0 (Real.pi / 2), ∫⁻ β in Ioo 0 (Real.pi / 2),
        ENNReal.ofReal ((∑ c, ((B.residualTrig c).eval β θ) ^ 2) * Real.sin θ) :=
    setLIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ by
      have hs : 0 ≤ Real.sin θ :=
        Real.sin_nonneg_of_nonneg_of_le_pi hθ.1.le (by linarith [hθ.2, Real.pi_pos])
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun β ↦ ?_
      rw [← ENNReal.ofReal_mul hs, mul_comm]
  have hmeas : AEMeasurable (Function.uncurry fun θ β ↦
      ENNReal.ofReal ((∑ c, ((B.residualTrig c).eval β θ) ^ 2) * Real.sin θ))
      ((volume.restrict (Ioo 0 (Real.pi / 2))).prod (volume.restrict (Ioo 0 (Real.pi / 2)))) :=
    ((hFc.comp continuous_swap).mul (Real.continuous_sin.comp continuous_fst)).measurable
      |>.ennreal_ofReal.aemeasurable
  have h3 : ∀ β, ∫⁻ θ in Ioo 0 (Real.pi / 2),
      ENNReal.ofReal ((∑ c, ((B.residualTrig c).eval β θ) ^ 2) * Real.sin θ) =
        ENNReal.ofReal (∫ θ in (0 : ℝ)..(Real.pi / 2),
          (∑ c, ((B.residualTrig c).eval β θ) ^ 2) * Real.sin θ) := fun β ↦
    setLIntegral_Ioo_ofReal_eq_ofReal_intervalIntegral (by linarith [Real.pi_pos])
      ((hFc.comp (Continuous.prodMk_right β)).mul Real.continuous_sin).continuousOn
      fun θ hθ ↦ mul_nonneg (hF0 β θ)
        (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1.le (by linarith [hθ.2, Real.pi_pos]))
  have hG : Continuous fun β ↦ ∫ θ in (0 : ℝ)..(Real.pi / 2),
      (∑ c, ((B.residualTrig c).eval β θ) ^ 2) * Real.sin θ :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun β θ ↦ (∑ c, ((B.residualTrig c).eval β θ) ^ 2) * Real.sin θ)
      (hFc.mul (Real.continuous_sin.comp continuous_snd)) _ _
  unfold compactifiedResidualEnergy
  rw [lintegral_congr h1, lintegral_sphere_comp_polarAngle_of_symm H hsym, h2,
    lintegral_lintegral_swap hmeas, lintegral_congr h3,
    setLIntegral_Ioo_ofReal_eq_ofReal_intervalIntegral (by linarith [Real.pi_pos])
      hG.continuousOn fun β _ ↦
      intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun θ hθ ↦
        mul_nonneg (hF0 β θ) (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1
          (by linarith [hθ.2, Real.pi_pos])),
    ← ENNReal.ofReal_mul (by positivity)]

end CandidateCoefficients

end NavierStokes.SpectralProfile
