/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Source.Coefficients.Correction
public import Euler.Transverse.Packets.Data.Time
import Euler.Analysis.Cylinder.Lp.FullTime

/-!
# Normalized coordinates `z = k F⁻¹ W` and their derivatives

The packet fields are written in the coordinates `z = k F⁻¹ W` of the deformation `F` of the base
flow. The time derivative of `F⁻¹` is `-F⁻¹ ∇U`, derived from the prescribed deformation up to
the endpoints of the time interval, so `∂ₜz = k (F⁻¹ ∂ₜW - F⁻¹ (∇U) W)`. The spatial derivative
of `z` is related to that of `W` by the product rule. The coordinates of a packet field are again
a packet field.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.5.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.3, 1.4 and 9.
-/

public section

noncomputable section

namespace Euler.PacketCoordinates

open Set ContinuousLinearMap InnerProductSpace Euler.PacketPointJets Euler.PacketProfileRecursion
  Euler.PacketCylinderField Euler.PacketCorrectionCoefficients Euler.TransversePacketProvider
  Euler.LpCylinderRectangular
open scoped ContDiff

private local instance : NormedAddCommGroup ℝ^3 := inferInstance
private local instance : NormedSpace ℝ ℝ^3 := inferInstance

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  (D : Data U)

/-- The normalized coordinates `k F⁻¹ W`. -/
@[expose] def coordinate (k : ℝ) (W : VectorField) : VectorField :=
  fun z ↦ k • rawInverse D z (W z)

/-- The time derivative of `F⁻¹` at a space-time point. -/
@[expose] def inverseTime (z : Domain) : ℝ^3 →L[ℝ] ℝ^3 :=
  D.inverseDerivative (D.clamp z.1) z.2.1

/-- The time derivative of `F⁻¹` as a coefficient path. -/
@[expose] def inverseTimeCoefficient : Coefficient D.T (inverseTime D) where
  path := D.inverseDerivative
  orbit := D.inverseDerivative_orbit
  raw_eq t x θ := by simp only [inverseTime, Data.clamp_coe]

/-- The time derivative `k (∂ₜF⁻¹ W + F⁻¹ ∂ₜW)` of the coordinates. -/
@[expose] def coordinateTime (k : ℝ) (W Wt : VectorField) : VectorField :=
  fun z ↦ k • (inverseTime D z (W z) + rawInverse D z (Wt z))

/-- `∂ₜz = k (F⁻¹ ∂ₜW - F⁻¹ (∇U) W)`. -/
theorem coordinateTime_formula (k : ℝ) (W Wt : VectorField) (z : Domain) :
    coordinateTime D k W Wt z =
      k • (rawInverse D z (Wt z) - rawInverse D z (D.strain z (W z))) := by
  change k • (-rawInverse D z (D.strain z (W z)) + rawInverse D z (Wt z)) = _
  congr 1
  abel

/-- Applying `F` to the coordinates gives `k W`. -/
private theorem frame_coordinate (k : ℝ) (W : VectorField) (z : Domain) :
    rawFrame D z (coordinate D k W z) = k • W z := by
  simp only [coordinate, rawFrame, rawInverse, map_smul, D.inverse_right]

/-- Recovery of `W` from its coordinates when `k ≠ 0`. -/
private theorem reconstruct (k : ℝ) (hk : k ≠ 0) (W : VectorField) (z : Domain) :
    W z = k⁻¹ • rawFrame D z (coordinate D k W z) := by
  rw [frame_coordinate, smul_smul, inv_mul_cancel₀ hk, one_smul]

/-- The component of the coordinates along `m₀` is `k` times the normal component of `W`. -/
theorem normal_coordinate (k : ℝ) (W : VectorField) (z : Domain) :
    ⟪D.m₀, coordinate D k W z⟫_ℝ = k*⟪D.normalField z, W z⟫_ℝ := by
  change ⟪D.m₀, k • rawInverse D z (W z)⟫_ℝ =
    k*⟪(rawInverse D z).adjoint D.m₀, W z⟫_ℝ
  rw [inner_smul_right, adjoint_inner_left]

section Fields

variable {P : ℝ} [Fact (0 < P)] {W Wt : VectorField}
  (G : Field P D.T W) (Gt : Field P D.T Wt)

/-- The coordinates of a packet field, as a packet field. -/
@[expose] def coordinateField (k : ℝ) : Field P D.T (coordinate D k W) :=
  ((inverseCoefficient D).multiply G).smul k

/-- The time derivative of the coordinates, as a packet field. -/
@[expose] def coordinateTimeField (k : ℝ) : Field P D.T (coordinateTime D k W Wt) :=
  (((inverseTimeCoefficient D).multiply G).add ((inverseCoefficient D).multiply Gt)).smul k

/-- The coordinate field has time derivative `coordinateTimeField`. -/
theorem coordinateField_time (k : ℝ) (hW : TimeDerivative D.T_pos.le G Gt) :
    TimeDerivative D.T_pos.le (coordinateField D G k) (coordinateTimeField D G Gt k) := by
  intro t
  have h := (fullProduct_hasDerivWithinAt P D.T D.T_pos.le D.FInv.field D.inverseDerivative
    D.inverse_hasDerivWithinAt G.path Gt.path hW t).const_smul k
  exact h

include G in
/-- Product rule relating the spatial derivatives of `W` and of its coordinates. -/
theorem normalized_spatial_derivative (k : ℝ) (hk : k ≠ 0)
    (t : Icc (0 : ℝ) D.T) (x : ℝ^3) (θ : ℝ) (v : SpatialDomain) :
    k • rawInverse D (t, (x, θ)) (fderiv ℝ (fun y ↦ W (t, y)) (x, θ) v) =
      rawInverse D (t, (x, θ))
        (fderiv ℝ (D.F.field t : ℝ^3 → ℝ^3 →L[ℝ] ℝ^3) x v.1
          (coordinate D k W (t, (x, θ)))) +
        fderiv ℝ (fun y ↦ coordinate D k W (t, y)) (x, θ) v := by
  have hfst : HasFDerivAt (fun y : SpatialDomain ↦ y.1) (fst ℝ ℝ^3 ℝ) (x, θ) :=
    hasFDerivAt_fst
  have hF := ((D.F.smooth t).differentiable (by simp) x).hasFDerivAt.comp (x, θ) hfst
  have hZ := (((coordinateField D G k).raw_smooth t).differentiable (by simp) (x, θ)).hasFDerivAt
  have h := (hF.clm_apply hZ).const_smul k⁻¹
  have he : (fun y : SpatialDomain ↦ W (t, y)) =
      fun y ↦ k⁻¹ • D.F.field t y.1 (coordinate D k W (t, y)) := by
    funext y
    simpa only [rawFrame, Data.clamp_coe] using reconstruct D k hk W (t, y)
  have hh : fderiv ℝ (fun y : SpatialDomain ↦
      k⁻¹ • D.F.field t y.1 (coordinate D k W (t, y))) (x, θ) =
      k⁻¹ • ((D.F.field t x).comp
        (fderiv ℝ (fun y ↦ coordinate D k W (t, y)) (x, θ)) +
        ((fderiv ℝ (D.F.field t : ℝ^3 → ℝ^3 →L[ℝ] ℝ^3) x).comp
          (fst ℝ ℝ^3 ℝ)).flip (coordinate D k W (t, (x, θ)))) := by
    convert! h.fderiv using 1
  rw [he, hh]
  simp only [smul_apply, add_apply,
    ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, rawInverse, Data.clamp_coe, map_smul, map_add,
    D.inverse_left, smul_smul, mul_inv_cancel₀ hk, one_smul]
  abel

end Fields
end Euler.PacketCoordinates
