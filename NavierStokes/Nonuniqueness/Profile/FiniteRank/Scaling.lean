/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.LinearizedResidual
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.Pressure

/-!
# Scalar multiples of decaying finite-rank fields

For a real number `c`, `c • B` multiplies the four coefficient arrays of
`B : DecayingCoefficients M L` by `c` and keeps the scale. Its Cartesian velocity and pressure are
`c` times those of `B` (`cartesianVelocity_smul`, `cartesianPressure_smul`), since every radial
factor is linear in its column and the meridional and azimuthal fields are linear in their radial
factors (`PDE.FDeriv.Spherical.meridionalField_const_mul`,
`PDE.FDeriv.Spherical.azimuthalField_const_mul`). The stationary linearization and the gradient
are linear in the field (`NavierStokes.stationaryVelocityLinearization_const_smul`,
`NavierStokes.gradient_const_smul_field`). Every theorem about decaying fields applies to `c • B`
itself, whose scale is that of `B`.
-/

@[expose] public noncomputable section

namespace PDE.FDeriv.Spherical

/-- A meridional field is linear in its two radial factors. -/
theorem meridionalField_const_mul (c : ℝ) (F G S T : ℝ → ℝ) (x : ℝ^3) :
    meridionalField (fun r ↦ c * F r) (fun r ↦ c * G r) S T x =
      c • meridionalField F G S T x := by
  simp only [meridionalField, smul_add, smul_smul]
  congr 2 <;> ring

/-- An azimuthal field is linear in its radial factor. -/
theorem azimuthalField_const_mul (c : ℝ) (H A : ℝ → ℝ) (x : ℝ^3) :
    azimuthalField (fun r ↦ c * H r) A x = c • azimuthalField H A x := by
  simp only [azimuthalField, ← WithLp.toLp_smul]
  congr 1
  ext i
  fin_cases i <;> simp <;> ring

end PDE.FDeriv.Spherical

namespace NavierStokes

open PDE

variable {n : ℕ}

/-- The stationary linearization is linear in the field, at every point and with no regularity
hypothesis. -/
theorem stationaryVelocityLinearization_const_smul (U v : ℝ^n → ℝ^n) (c : ℝ) (x : ℝ^n) :
    stationaryVelocityLinearization U (c • v) x = c • stationaryVelocityLinearization U v x := by
  have hD : fderiv ℝ (c • v) = c • fderiv ℝ v := fderiv_const_smul_field c
  have hP (i : Fin n) : (∂[i] (c • v)) = c • ∂[i] v :=
    funext fun y ↦ partialDeriv_const_smul (f := v) c
  have hL : PDE.laplacian (c • v) x = c • PDE.laplacian v x := by
    simp only [PDE.laplacian, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show (fun y ↦ (∂[i] (c • v)) y) = fun y ↦ c • (∂[i] v) y from funext fun y ↦ by
      rw [hP]; rfl]
    exact partialDeriv_const_smul c
  simp only [stationaryVelocityLinearization, PDE.advectiveDerivative, hD, hL, Pi.smul_apply,
    map_smul, smul_add, smul_sub]
  simp only [FunLike.coe_smul, Pi.smul_apply]
  module

/-- The gradient of a real function on a real inner product space is linear in the function,
with no regularity hypothesis. -/
theorem gradient_const_smul_field {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] (c : ℝ) (f : F → ℝ) : gradient (c • f) = c • gradient f := by
  funext x
  simp only [gradient, fderiv_const_smul_field, Pi.smul_apply, map_smulₛₗ, starRingEnd_apply,
    star_trivial]

end NavierStokes

namespace NavierStokes.SpectralProfile.Eigenpair

/-- The source divergence stencil is linear in the column. -/
theorem divergenceCoefficients_smul (c : ℝ) {N : ℕ} (l : ℕ) (v : Fin N → ℝ) :
    divergenceCoefficients l (c • v) = c • divergenceCoefficients l v := by
  simp only [divergenceCoefficients, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]

/-- A physical radial factor is linear in its column. -/
theorem physicalRadialMode_smul (c : ℝ) {N : ℕ} (scale : ℝ) (b : ℕ) (v : Fin N → ℝ) :
    physicalRadialMode scale b (c • v) = fun r ↦ c * physicalRadialMode scale b v r := by
  funext r
  simp only [physicalRadialMode, map_smul, smul_eq_mul]
  ring

end NavierStokes.SpectralProfile.Eigenpair

namespace NavierStokes.Nonuniqueness.FiniteRank

open NavierStokes.SpectralProfile.Eigenpair (physicalRadialMode divergenceCoefficients
  evenSineBranch divergenceCoefficients_smul physicalRadialMode_smul)

namespace DecayingCoefficients

variable {M L : ℕ}

/-- Multiplication of the four coefficient arrays by a real number, with the scale kept. -/
instance : SMul ℝ (DecayingCoefficients M L) where
  smul c B :=
    { scale := B.scale, radial := c • B.radial, storedPolar := c • B.storedPolar,
      swirl := c • B.swirl, pressure := c • B.pressure }

variable (c : ℝ) (B : DecayingCoefficients M L)

/-- Scaling a decaying field preserves its spatial scale. -/
@[simp] theorem smul_scale : (c • B).scale = B.scale := rfl

/-- Scalar multiplication scales the radial coefficient array. -/
@[simp] theorem smul_radial : (c • B).radial = c • B.radial := rfl

/-- Scalar multiplication scales the stored polar coefficient array. -/
@[simp] theorem smul_storedPolar : (c • B).storedPolar = c • B.storedPolar := rfl

/-- Scalar multiplication scales the swirl coefficient array. -/
@[simp] theorem smul_swirl : (c • B).swirl = c • B.swirl := rfl

/-- Scalar multiplication scales the pressure coefficient array. -/
@[simp] theorem smul_pressure : (c • B).pressure = c • B.pressure := rfl

/-- The Cartesian velocity of `c • B` is `c` times that of `B`. -/
theorem cartesianVelocity_smul : (c • B).cartesianVelocity = c • B.cartesianVelocity := by
  funext x
  simp only [cartesianVelocity, cartesianMeridionalMode, cartesianAzimuthalMode,
    Pi.smul_apply, Finset.smul_sum, smul_add]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [← PDE.FDeriv.Spherical.meridionalField_const_mul,
    ← PDE.FDeriv.Spherical.azimuthalField_const_mul]
  congr 2
  · exact physicalRadialMode_smul c _ _ (fun m ↦ B.radial m l)
  · have h : evenSinePolarCoefficients (fun m ↦ (c • B).radial m l) l =
        c • evenSinePolarCoefficients (fun m ↦ B.radial m l) l := by
      rw [evenSinePolarCoefficients, evenSinePolarCoefficients,
        show (fun k ↦ (c • B).radial k l) = c • fun k ↦ B.radial k l from rfl,
        divergenceCoefficients_smul, smul_comm]
    funext r
    rw [physicalEvenSinePolarMode, physicalEvenSinePolarMode, h, physicalRadialMode_smul]
    rfl
  · exact physicalRadialMode_smul c _ _ (fun m ↦ B.swirl m l)

/-- The Cartesian pressure of `c • B` is `c` times that of `B`. -/
theorem cartesianPressure_smul : (c • B).cartesianPressure = c • B.cartesianPressure := by
  funext x
  simp only [cartesianPressure, pressureCoefficients,
    SpectralProfile.CandidateCoefficients.cartesianPressure, smul_pressure, smul_scale,
    Pi.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  ring

end DecayingCoefficients

end NavierStokes.Nonuniqueness.FiniteRank
