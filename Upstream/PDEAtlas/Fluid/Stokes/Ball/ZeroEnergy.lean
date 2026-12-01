/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import Upstream.PDEAtlas.Fluid.Stokes.Ball.BasisSector
public import PDE.Spaces.Sobolev.Inequalities.Poincare.Mean.ZeroGradient
public import PDE.CoordinateSystems.Axisymmetric.Representative

/-!
# Sector fields with zero gradient energy on a ball

## Motivation

The Neumann-type Stokes problem on a ball has the eigenvalue `0`. Which fields of a symmetry
sector have `‖∇u‖ = 0`, and so are its eigenfunctions?

## The idea

A field of `H¹(B(0, R))³` whose weak gradient vanishes is almost everywhere a constant vector,
because the ball is connected. A constant vector that commutes with the rotation by `π` about
the axis has no component across the axis, so it is a multiple of `e_z`. The reflection in the
equatorial plane turns `e_z` into `-e_z`, so the multiple is `0` in the even sector.

## Main results

* `sectorValue_ae_eq_smul_zeroMode_of_energy_eq_zero` (scope: all radii, both sectors): a field
  of the sector with zero gradient energy is `c e_z` almost everywhere, with `c = 0` in the even
  sector.
* `sectorValue_eq_zero_of_energy_eq_zero` (scope: all radii, the even sector): its value is `0`.

## Relations

The constancy is `SobolevSpace.exists_ae_eq_const_of_weak_gradient_zero`. The sector conditions
are those of `mem_sectorSubmodule_iff`. `zeroMode_weak_eigen` is the converse: `e_z` satisfies
the weak eigenvalue equation with eigenvalue `0`. This is Step 4 of Appendix E of Hou, Wang and
Yang: "the unique axisymmetric zero mode".

## What stays open

Nothing.

## References

* T. Y. Hou, Y. Wang and C. Yang, "Nonuniqueness of Leray-Hopf solutions to the unforced
  incompressible 3D Navier-Stokes Equation", arXiv:2509.25116v3, Appendix E, Step 4, p. 76.
  <https://arxiv.org/abs/2509.25116v3>
-/

@[expose] public noncomputable section

open MeasureTheory Set PDE.CoordinateSystems SobolevSpace SobolevSpace.GraphSpace
open scoped RealInnerProductSpace Sobolev

namespace PDE.Fluid.Stokes.Ball

/-- **Step 4 of Appendix E** (Hou, Wang and Yang, p. 76). Let `u` be a field of the sector space
of `H¹(B(0, R))³` with `‖∇u‖²_{L²} = 0`. Then `u = c e_z` almost everywhere on the ball for some
number `c`, and `c = 0` in the even sector: "`u` is a Cartesian constant, and axisymmetry leaves
only multiples of `e_z`", which "is absent from the even `U` sector". -/
theorem sectorValue_ae_eq_smul_zeroMode_of_energy_eq_zero {R : ℝ} (hR : 0 < R) {odd : Bool}
    (u : sectorSubmodule R odd) (h : sectorEnergyForm R 0 odd u u = 0) :
    ∃ c : ℝ, (odd = false → c = 0) ∧
      (sectorValue R odd u : ℝ^3 → ℝ^3) =ᵐ[volume.restrict (Metric.ball (0 : ℝ^3) R)]
        fun x ↦ c • zeroMode x := by
  have hfin : IsFiniteMeasure (volume.restrict (Metric.ball (0 : ℝ^3) R)) :=
    ⟨by simpa using (measure_ball_lt_top : volume (Metric.ball (0 : ℝ^3) R) < ⊤)⟩
  have hne : Filter.NeBot (ae (volume.restrict (Metric.ball (0 : ℝ^3) R))) := by
    rw [ae_neBot]
    exact fun h0 ↦ (Metric.measure_ball_pos volume (0 : ℝ^3) hR).ne'
      (Measure.restrict_eq_zero.mp h0)
  set U := ballFieldsCLM R (u : BallH1Field R) with hU
  -- the weak gradient vanishes
  have hgrad : ballGradientCLM R (u : BallH1Field R) = 0 := by
    rw [sectorEnergyForm_apply, zero_mul, add_zero, real_inner_self_eq_norm_sq] at h
    exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h)
  have hgrad_ae : (vectorWkpGradientCLM U : ℝ^3 → ℝ^(3 * 3))
      =ᵐ[volume.restrict (Metric.ball (0 : ℝ^3) R)] 0 := by
    rw [hU, ← ballGradientCLM_apply, hgrad]
    exact Lp.coeFn_zero _ _ _
  -- each component is almost everywhere constant
  have hconst (i : Fin 3) : ∃ c : ℝ, (fun x ↦ vectorWkpValueCLM U x i)
      =ᵐ[volume.restrict (Metric.ball (0 : ℝ^3) R)] fun _ ↦ c := by
    refine exists_ae_eq_const_of_weak_gradient_zero Metric.isOpen_ball
      ((convex_ball (0 : ℝ^3) R).isConnected (Metric.nonempty_ball.mpr hR)) ?_ fun j ↦ ?_
    · exact ((EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp'
        (Lp.memLp (vectorWkpValueCLM U))).integrable one_le_two
    · refine (hasWeakDerivativeOn_vectorWkpGradientCLM U i j).congr_ae
        (Filter.EventuallyEq.refl _ _) ?_
      filter_upwards [hgrad_ae] with x hx
      rw [hx]
      rfl
  choose c hc using hconst
  have hval : (vectorWkpValueCLM U : ℝ^3 → ℝ^3)
      =ᵐ[volume.restrict (Metric.ball (0 : ℝ^3) R)] fun _ ↦ WithLp.toLp 2 c := by
    filter_upwards [hc 0, hc 1, hc 2] with x h0 h1 h2
    ext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  obtain ⟨-, hrot, hrefl⟩ := mem_sectorSubmodule_iff.mp u.2
  -- the rotation by `π` about the axis fixes the constant vector
  have hval_rot : (fun x ↦ vectorWkpValueCLM U (axisRotation Real.pi x))
      =ᵐ[volume.restrict (Metric.ball (0 : ℝ^3) R)] fun _ ↦ WithLp.toLp 2 c :=
    (measurePreserving_axisRotation_ball R Real.pi).quasiMeasurePreserving.ae_eq_comp hval
  obtain ⟨x, hx1, hx2, hx3⟩ := ((hrot Real.pi).and (hval.and hval_rot)).exists
  have hfix : (WithLp.toLp 2 c : ℝ^3) = axisRotation Real.pi (WithLp.toLp 2 c) := by
    have h2 : vectorWkpValueCLM U x = WithLp.toLp 2 c := hx2
    have h3 : vectorWkpValueCLM U (axisRotation Real.pi x) = WithLp.toLp 2 c := hx3
    have h1 : vectorWkpValueCLM U (axisRotation Real.pi x) =
        axisRotation Real.pi (vectorWkpValueCLM U x) := hx1
    exact h3.symm.trans (h1.trans (congrArg _ h2))
  have hc0 : c 0 = 0 := by
    have h0 := congrFun (congrArg WithLp.ofLp hfix) 0
    simp only [axisRotation_apply_zero, Real.cos_pi, Real.sin_pi] at h0
    linarith
  have hc1 : c 1 = 0 := by
    have h1 := congrFun (congrArg WithLp.ofLp hfix) 1
    simp only [axisRotation_apply_one, Real.cos_pi, Real.sin_pi] at h1
    linarith
  -- the reflection gives the parity of the axial component
  have hval_refl : (fun x ↦ vectorWkpValueCLM U (equatorialReflection x))
      =ᵐ[volume.restrict (Metric.ball (0 : ℝ^3) R)] fun _ ↦ WithLp.toLp 2 c :=
    (measurePreserving_equatorialReflection_ball R).quasiMeasurePreserving.ae_eq_comp hval
  obtain ⟨y, hy1, hy2, hy3⟩ := (hrefl.and (hval.and hval_refl)).exists
  have hpar : (WithLp.toLp 2 c : ℝ^3) =
      sectorSign odd • equatorialReflection (WithLp.toLp 2 c) := by
    have h2 : vectorWkpValueCLM U y = WithLp.toLp 2 c := hy2
    have h3 : vectorWkpValueCLM U (equatorialReflection y) = WithLp.toLp 2 c := hy3
    have h1 : vectorWkpValueCLM U (equatorialReflection y) =
        sectorSign odd • equatorialReflection (vectorWkpValueCLM U y) := hy1
    exact h3.symm.trans (h1.trans (congrArg (fun v ↦ sectorSign odd • equatorialReflection v) h2))
  refine ⟨c 2, fun hodd ↦ ?_, ?_⟩
  · have h2 := congrFun (congrArg WithLp.ofLp hpar) 2
    simp only [hodd, sectorSign, Bool.false_eq_true, ↓reduceIte, one_smul,
      equatorialReflection_apply_two] at h2
    linarith
  · rw [sectorValue_apply, ballValueCLM_apply]
    refine hval.trans (Filter.Eventually.of_forall fun x ↦ ?_)
    ext i
    fin_cases i <;> simp [zeroMode, hc0, hc1]

/-- In the even sector a field with zero gradient energy has value `0`: the eigenvalue `0` does
not occur there. -/
theorem sectorValue_eq_zero_of_energy_eq_zero {R : ℝ} (hR : 0 < R)
    (u : sectorSubmodule R false) (h : sectorEnergyForm R 0 false u u = 0) :
    sectorValue R false u = 0 := by
  obtain ⟨c, hc, hae⟩ := sectorValue_ae_eq_smul_zeroMode_of_energy_eq_zero hR u h
  rw [hc rfl] at hae
  refine Lp.ext (hae.trans ?_)
  have h0 := Lp.coeFn_zero (ℝ^3) 2 (volume.restrict (Metric.ball (0 : ℝ^3) R))
  filter_upwards [h0] with x hx
  rw [hx, zero_smul]
  rfl

end PDE.Fluid.Stokes.Ball
