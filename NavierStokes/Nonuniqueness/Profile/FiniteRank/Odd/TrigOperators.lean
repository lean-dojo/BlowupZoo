/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.Odd.TrigFrame
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.Odd.LinearizedResidual
public import NavierStokes.Nonuniqueness.Profile.CompactifiedTrigOrigin
import PDE.FDeriv.Laplacian.Congruence

/-!
# The Laplacian, the derivative and the linearized residual of an odd field as tables

At `β = 0` the velocity tables of an odd finite-rank field take the values of the constant axial
field `a e₃`, `a` the coefficient sum of the first radial column, and at `β = π` those of
`-a e₃`, since every radial cosine `cos((2m+1)β)` changes sign there and the vanishing family
is zero at both ends. The tables are therefore `OriginSupported`, so the weighted frame
components of the vector Laplacian and of the derivative of the Cartesian field are the values
of `radialLaplacian + originAngularLaplacian` and `originGradient` at every point of radius
`s tan β`, `β ∈ (0, π/2)`, and polar angle `θ ∈ (0, π)`. With the drift, the two transport
terms with a profile of the same scale, the multiple `λ tan β · U` of the field and the stored
pressure gradient, the weighted frame components of the velocity-pressure residual
`linearizedPressureResidual` are the values of the table `residualTrig`.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank

open PDE.Analysis PDE.Analysis.TrigPoly2 PDE.CoordinateSystems PDE.CoordinateSystems.Spherical Set
open NavierStokes.SpectralProfile.CompactifiedTrig (drift convection radialLaplacian
  pressureGradient OriginSupported originAngularLaplacian originGradient
  inner_frame_laplacian_origin inner_frame_fderiv_field_origin field)
open NavierStokes.SpectralProfile.Eigenpair (oddCosineMode firstScalarAngularBasis
  firstPolarAngularBasis)
open OddTrig
open scoped RealInnerProductSpace Topology

/-- Every radial cosine `cos((2m+1)β)` is `-1` at `β = π`. -/
theorem oddCosineMode_pi (m : ℕ) : oddCosineMode m Real.pi = -1 := by
  rw [oddCosineMode, show (2 * (m : ℝ) + 1) * Real.pi = ((2 * m + 1 : ℕ) : ℝ) * Real.pi by
    push_cast; ring, Real.cos_nat_mul_pi, (odd_two_mul_add_one m).neg_one_pow]

/-- Every column of the layout changes sign between `β = 0` and `β = π`. -/
theorem oddRadialEvaluation_pi {N : ℕ} (l : ℕ) (c : Fin N → ℝ) :
    oddRadialEvaluation N l Real.pi c = -oddRadialEvaluation N l 0 c := by
  have h0 (m : ℕ) : oddCosineMode m 0 = 1 := by simp [oddCosineMode]
  by_cases hl : l = 0
  · simp only [oddRadialEvaluation, oddRadialMode, hl, ite_true, LinearMap.coe_mk,
      AddHom.coe_mk, oddCosineMode_pi, h0, mul_neg, mul_one, Finset.sum_neg_distrib]
  · simp only [oddRadialEvaluation, oddRadialMode, hl, ite_false, LinearMap.coe_mk,
      AddHom.coe_mk, vanishingCosineMode, oddCosineMode_pi, h0, sub_self, mul_zero,
      Finset.sum_const_zero, neg_zero]

namespace OddCoefficients

variable {M L N K Nβ Nθ : ℕ} (B : OddCoefficients M L)
  (A : NavierStokes.SpectralProfile.CandidateCoefficients N K)

/-- At `β = 0` the radial component is that of the axial field `a e₃`. -/
theorem radialComponent_zero (θ : ℝ) :
    B.radialComponent 0 θ = B.originAxialCoefficient * Real.cos θ := by
  simp only [radialComponent, originAxialCoefficient, oddRadialEvaluation_zero, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  by_cases hl : l.val = 0
  · simp [hl, firstScalarAngularBasis l hl]
  · simp [hl]

/-- At `β = 0` the polar component is that of the axial field `a e₃`. -/
theorem polarComponent_zero (θ : ℝ) :
    B.polarComponent 0 θ = -(B.originAxialCoefficient * Real.sin θ) := by
  simp only [polarComponent, originAxialCoefficient, Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  by_cases hl : l.val = 0
  · have h := physicalOddRadialMode_polar_zero_first B.scale (fun m ↦ B.radial m l) l hl
    rw [physicalOddRadialMode_apply] at h
    simp only [zero_div, Real.arctan_zero, Real.cos_zero, one_mul] at h
    have hcol : (fun m ↦ B.polar m l) = oddPolarCoefficients (fun m ↦ B.radial m l) l := rfl
    rw [hcol, h, firstPolarAngularBasis l hl, ite_eq_left hl]
    ring
  · have hl' : (l : ℕ) ≠ 0 := hl
    simp [oddRadialEvaluation_zero, hl']

/-- At `β = 0` the swirl component vanishes. -/
theorem swirlComponent_zero (θ : ℝ) : B.swirlComponent 0 θ = 0 := by
  simp [swirlComponent, vanishingCosineMode_zero]

/-- At `β = π` the radial component is minus its value at `β = 0`. -/
theorem radialComponent_pi (θ : ℝ) : B.radialComponent Real.pi θ = -B.radialComponent 0 θ := by
  simp only [radialComponent, oddRadialEvaluation_pi, neg_mul, Finset.sum_neg_distrib]

/-- At `β = π` the polar component is minus its value at `β = 0`. -/
theorem polarComponent_pi (θ : ℝ) : B.polarComponent Real.pi θ = -B.polarComponent 0 θ := by
  simp only [polarComponent, oddRadialEvaluation_pi, neg_mul, Finset.sum_neg_distrib]

/-- At `β = π` the swirl component vanishes. -/
theorem swirlComponent_pi (θ : ℝ) : B.swirlComponent Real.pi θ = 0 := by
  simp [swirlComponent, vanishingCosineMode, oddCosineMode_pi]

/-- The velocity tables have the values of `a e₃` at `β = 0` and of `-a e₃` at `β = π`. -/
theorem velocityTrig_originSupported : OriginSupported B.velocityTrig where
  one_le := by omega
  cosβOnly c := B.velocityTrig_coeff_sin_β c
  radial_coeff_sin_θ := B.radialTrig_coeff_sin_θ
  polar_coeff_cos_θ := B.polarTrig_coeff_cos_θ
  swirl_coeff_cos_θ := B.swirlTrig_coeff_cos_θ
  endpoint_zero := ⟨B.originAxialCoefficient, fun θ ↦ by
    simp only [velocityTrig, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, eval_radialTrig, eval_polarTrig, eval_swirlTrig]
    exact ⟨B.radialComponent_zero θ, B.polarComponent_zero θ, B.swirlComponent_zero θ⟩⟩
  endpoint_pi := ⟨-B.originAxialCoefficient, fun θ ↦ by
    simp only [velocityTrig, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, eval_radialTrig, eval_polarTrig, eval_swirlTrig]
    refine ⟨?_, ?_, B.swirlComponent_pi θ⟩
    · rw [B.radialComponent_pi, B.radialComponent_zero]
      ring
    · rw [B.polarComponent_pi, B.polarComponent_zero]
      ring⟩

variable {β θ : ℝ}

/-- The weighted vector Laplacian of the field in frame components. -/
theorem inner_frame_laplacian (hs : 0 < B.scale) (hβ : β ∈ Ioo 0 (Real.pi / 2))
    (hθ : θ ∈ Ioo 0 Real.pi) (φ : ℝ) (h₁ : 2 * M + 3 + 4 ≤ Nβ) (h₂ : 2 * L + 1 ≤ Nθ)
    (k : Fin 3) :
    Real.sin β / Real.cos β ^ 2 * ⟪frame θ φ k,
      PDE.laplacian B.cartesianVelocity (point (B.scale * Real.tan β) θ φ)⟫ =
      (radialLaplacian B.scale B.velocityTrig k + originAngularLaplacian B.scale B.velocityTrig k :
        TrigPoly2 Nβ Nθ ℝ).eval β θ := by
  have hu := B.cartesianVelocity_eventuallyEq (point_notMem_symmetryAxis (mul_tan_pos hs hβ) hθ φ)
  rw [EuclideanLaplacian.laplacian_congr_nhds hu]
  exact inner_frame_laplacian_origin hs hβ hθ φ B.velocityTrig_originSupported h₁ h₂ k

/-- The frame matrix of the derivative of the field. -/
theorem inner_frame_fderiv (hs : 0 < B.scale) (hβ : β ∈ Ioo 0 (Real.pi / 2))
    (hθ : θ ∈ Ioo 0 Real.pi) (φ : ℝ) (h₁ : 2 * M + 3 + 3 ≤ Nβ) (h₂ : 2 * L + 1 ≤ Nθ)
    (i j : Fin 3) :
    ⟪frame θ φ i, fderiv ℝ B.cartesianVelocity (point (B.scale * Real.tan β) θ φ)
      (frame θ φ j)⟫ =
        (originGradient B.scale B.velocityTrig i j : TrigPoly2 Nβ Nθ ℝ).eval β θ := by
  have hu := B.cartesianVelocity_eventuallyEq (point_notMem_symmetryAxis (mul_tan_pos hs hβ) hθ φ)
  rw [hu.fderiv_eq]
  exact inner_frame_fderiv_field_origin hs hβ hθ φ B.velocityTrig_originSupported h₁ h₂ i j

/-- The velocity tables are odd about `β = π/2`: no cosine of even and no sine of odd frequency
in `β`, so they are divisible by `cos β`. -/
theorem velocityTrig_coeff_of_even (c : Fin 3) (i j : Fin 2) (k : Fin (2 * M + 3 + 1))
    (l : Fin (2 * L + 1)) (h : Even (i.val + k.val)) : (B.velocityTrig c).coeff i j k l = 0 := by
  fin_cases c <;>
    simp only [velocityTrig, radialTrig, polarTrig, swirlTrig, radialTable, polarTable,
      swirlTable, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, coeff_sum,
      monomial] <;>
    refine Finset.sum_eq_zero fun _ _ ↦ ?_ <;>
    refine Finset.sum_eq_zero fun _ _ ↦ ?_
  all_goals
    try refine Finset.sum_eq_zero fun _ _ ↦ ?_
    refine ite_eq_right fun hc ↦ absurd h ?_
    rw [hc.1, hc.2.2.1]
    simp

/-- The weighted velocity-pressure residual `L_Ā φ - λ φ + μ ∇p` of the field at a profile with
the same scale, in frame components: drift, the two transport terms, the vector Laplacian, the
multiple `λ tan β · U` of the field and the stored pressure gradient. -/
def residualTrig (eigenvalue pressureMultiplier : ℝ) (k : Fin 3) : TrigPoly2 Nβ Nθ ℝ :=
  drift B.velocityTrig k + convection B.scale A.velocityTrig B.velocityTrig k +
    convection B.scale B.velocityTrig A.velocityTrig k -
    (radialLaplacian B.scale B.velocityTrig k + originAngularLaplacian B.scale B.velocityTrig k) -
    eigenvalue • (sinβ.mul (divCosβ (B.velocityTrig k))).resize +
    pressureMultiplier • pressureGradient B.scale B.pressureTrig k

/-- The weighted frame components of the velocity-pressure residual are the values of the
residual tables. -/
theorem inner_frame_linearizedPressureResidual (hs : 0 < B.scale) (hA : A.scale = B.scale)
    (hβ : β ∈ Ioo 0 (Real.pi / 2)) (hθ : θ ∈ Ioo 0 Real.pi) (φ : ℝ)
    (eigenvalue pressureMultiplier : ℝ) (h₁ : 2 * N + 1 + (2 * M + 3) + 3 ≤ Nβ)
    (h₂ : 2 * K + 2 * L + 1 ≤ Nθ) (k : Fin 3) :
    Real.sin β / Real.cos β ^ 2 * ⟪frame θ φ k, B.linearizedPressureResidual A eigenvalue
      pressureMultiplier (point (B.scale * Real.tan β) θ φ)⟫ =
      (B.residualTrig A eigenvalue pressureMultiplier k : TrigPoly2 Nβ Nθ ℝ).eval β θ := by
  have hr := mul_tan_pos hs hβ
  have hc : Real.cos β ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [hβ.1, Real.pi_pos], hβ.2⟩).ne'
  have hvalue : Real.sin β / Real.cos β ^ 2 * ⟪frame θ φ k,
      B.cartesianVelocity (point (B.scale * Real.tan β) θ φ)⟫ =
      ((sinβ.mul (divCosβ (B.velocityTrig k))).resize : TrigPoly2 Nβ Nθ ℝ).eval β θ := by
    have hq := eval_divCosβ_mul_cos _ (B.velocityTrig_coeff_of_even k) β θ
    rw [B.cartesianVelocity_point_eq_frameVector hr, inner_frame_frameVector,
      compactifiedProfile_mul_tan _ hs.ne' ⟨by linarith [hβ.1, Real.pi_pos], hβ.2⟩,
      eval_resize (by omega) (by omega), eval_mul, eval_sinβ]
    simp only [SpectralProfile.CompactifiedTrig.profile]
    rw [← hq]
    field_simp
  have hd := B.inner_frame_drift (Nβ := Nβ) (Nθ := Nθ) hs hβ hθ φ (by omega) (by omega) k
  have ht₁ := B.inner_frame_stationaryTransport A hs hA hβ hθ φ h₁ h₂ k
  have ht₂ := B.inner_frame_transportStationary A (Nβ := Nβ) (Nθ := Nθ) hs hA hβ hθ φ
    (by omega) (by omega) k
  have hl := B.inner_frame_laplacian (Nβ := Nβ) (Nθ := Nθ) hs hβ hθ φ (by omega) (by omega) k
  have hp := B.inner_frame_pressureGradient (Nβ := Nβ) (Nθ := Nθ) hs hβ hθ φ (by omega)
    (by omega) k
  have hres : B.linearizedPressureResidual A eigenvalue pressureMultiplier
      (point (B.scale * Real.tan β) θ φ) =
      (-(1 / 2) : ℝ) • (B.cartesianVelocity (point (B.scale * Real.tan β) θ φ) +
        fderiv ℝ B.cartesianVelocity (point (B.scale * Real.tan β) θ φ)
          (point (B.scale * Real.tan β) θ φ)) +
      PDE.advectiveDerivative A.cartesianVelocity B.cartesianVelocity
        (point (B.scale * Real.tan β) θ φ) +
      PDE.advectiveDerivative B.cartesianVelocity A.cartesianVelocity
        (point (B.scale * Real.tan β) θ φ) -
      PDE.laplacian B.cartesianVelocity (point (B.scale * Real.tan β) θ φ) -
      eigenvalue • B.cartesianVelocity (point (B.scale * Real.tan β) θ φ) +
      pressureMultiplier • _root_.gradient B.cartesianPressure
        (point (B.scale * Real.tan β) θ φ) := rfl
  rw [hres, inner_add_right, inner_sub_right, inner_sub_right, inner_add_right, inner_add_right,
    real_inner_smul_right _ _ eigenvalue, real_inner_smul_right _ _ pressureMultiplier]
  simp only [residualTrig, eval_add, eval_sub, eval_smul, Algebra.algebraMap_self,
    RingHom.id_apply]
  rw [eval_add] at hl
  linear_combination hd + ht₁ + ht₂ - hl - eigenvalue * hvalue + pressureMultiplier * hp

end OddCoefficients

end NavierStokes.Nonuniqueness.FiniteRank
