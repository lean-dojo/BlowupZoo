/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Field.Coordinate.Jets
public import Euler.Packets.Cylinder.Recursion.PressureLocality

/-!
# Coordinate form of the normalized residual

The normalized residual `rᵃ = κ⁻¹F⁻¹(W_t + MW + W·d̃W + d̃q)` of §3.5 is rewritten in the lifted
coordinates of §3.6, where `W = κFz` and the transport coefficient is `b = (κz, m₀·z)` as in
(3.42). The linear, metric and derivative-free quadratic coefficients that appear are the ones
built for the correction problem: `Euler.PacketCorrectionCoefficients.rawLinear`,
`Euler.PacketCorrectionCoefficients.rawMetric` and
`Euler.PacketCorrectionCoefficients.rawQuadratic`.

## Main definitions

* `transport`: the transport term `b·∇_{y,θ}Z`.
* `algebraic`: the derivative-free quadratic term from the frame derivative.
* `coordinatePressure`: the pressure term `k∇p + k²(∂_θp)m₀`.

## Main results

* `normalized_linear`: the linear part of the residual in coordinates.
* `normalized_pressure`: the pressure part of the residual in coordinates.
* `normalized_nonlinear`: the advection part of the residual in coordinates.
* `normalized_residual`: the three parts assembled.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Sections 3.5 and 3.6.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.3 to 1.5, 9 and 10.
-/

public section

noncomputable section

namespace Euler.PacketCoordinates

open Set ContinuousLinearMap InnerProductSpace Euler.PacketPointJets Euler.PacketProfileRecursion
  Euler.PacketCylinderField Euler.PacketCorrectionCoefficients Euler.TransversePacketProvider
  Euler.CylinderPathProduct
open scoped ContDiff

private local instance : NormedAddCommGroup ℝ^3 := inferInstance
private local instance : NormedSpace ℝ ℝ^3 := inferInstance

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  (D : Data U)

/-- The transport term `b·∇_{y,θ}Z` with `b = (κZ, m₀·Z)`. -/
@[expose] def transport (κ : ℝ) (Z : VectorField) (z : Domain) : ℝ^3 :=
  fderiv ℝ (fun y ↦ Z (z.1, y)) z.2 (κ • Z z, ⟪D.m₀, Z z⟫_ℝ)

/-- The derivative-free quadratic term `∑ᵢ Zᵢ Γᵢ(Z)` coming from the derivative of the parent
frame. -/
@[expose] def algebraic (κ : ℝ) (Z : VectorField) (z : Domain) : ℝ^3 :=
  ∑ i : Fin 3, (Z z) i • rawQuadratic D κ i z (Z z)

/-- The pressure term `k∇p + k²(∂_θp)m₀` before the metric is applied. -/
@[expose] def coordinatePressure (k : ℝ) (p : ScalarField) (z : Domain) : ℝ^3 :=
  k • pressureGradient p z + k^2 • ((pressureJet p z).2 angleDirection • D.m₀)

/-- The transport term splits into the label part `κ(Z·∇_y)Z` and the angle part `(m₀·Z)∂_θZ`. -/
private theorem transport_formula (κ : ℝ) (Z : VectorField) (z : Domain) :
    transport D κ Z z =
      κ • fderiv ℝ (fun y ↦ Z (z.1, y)) z.2 (Z z, 0) +
      ⟪D.m₀, Z z⟫_ℝ • fderiv ℝ (fun y ↦ Z (z.1, y)) z.2 (0, 1) := by
  have he : (κ • Z z, ⟪D.m₀, Z z⟫_ℝ) =
      κ • (Z z, (0 : ℝ)) + ⟪D.m₀, Z z⟫_ℝ • ((0 : ℝ^3), (1 : ℝ)) := by norm_num
  rw [transport, he, map_add, map_smul, map_smul]

/-- The quadratic term is `κF⁻¹` applied to the label derivative of the frame in the direction
`Z`. -/
theorem algebraic_formula (κ : ℝ) (Z : VectorField) (z : Domain) :
    algebraic D κ Z z =
      κ • rawInverse D z
        (fderiv ℝ (fun x ↦ rawFrame D (z.1, (x, z.2.2))) z.2.1 (Z z) (Z z)) := by
  let A := fderiv ℝ (fun x ↦ rawFrame D (z.1, (x, z.2.2))) z.2.1
  have hv : (∑ i : Fin 3, (Z z) i • EuclideanSpace.single i 1) = Z z :=
    sum_components (Z z)
  calc
    _ = ∑ i : Fin 3, κ • rawInverse D z (A ((Z z) i • EuclideanSpace.single i 1) (Z z)) := by
      apply Finset.sum_congr rfl
      intro i _
      change (Z z) i • (κ • rawInverse D z (A (EuclideanSpace.single i 1) (Z z))) = _
      simp only [map_smul, smul_apply]
      exact smul_comm _ _ _
    _ = κ • rawInverse D z (A (∑ i : Fin 3, (Z z) i • EuclideanSpace.single i 1) (Z z)) := by
      simp only [map_sum, sum_apply, Finset.smul_sum]
    _ = _ := by rw [hv]

/-- The two pressure contributions, multiplied by `kF⁻¹`, equal the metric applied to
`coordinatePressure`. -/
private theorem normalized_pressure (k : ℝ) (p : ScalarField) (z : Domain) :
    k • rawInverse D z
      (slowPressure (rawInverse D z) (pressureJet p z) +
        k • fastPressure (D.normalField z) (pressureJet p z)) =
      rawMetric D z (coordinatePressure D k p z) := by
  change k • rawInverse D z
      ((rawInverse D z).adjoint (pressureGradient p z) +
        k • ((pressureJet p z).2 angleDirection • (rawInverse D z).adjoint D.m₀)) =
    rawInverse D z ((rawInverse D z).adjoint
      (k • pressureGradient p z + k^2 • ((pressureJet p z).2 angleDirection • D.m₀)))
  simp only [map_add, map_smul, smul_add, smul_smul, pow_two]
  module

section Fields

variable {P : ℝ} [Fact (0 < P)] {W Wt : VectorField}
  (G : Field P D.T W) (Gt : Field P D.T Wt)

/-- The linear part of the residual, multiplied by `kF⁻¹`, is the coordinate time derivative plus
the linear coefficient term. -/
private theorem normalized_linear (k : ℝ) (hW : TimeDerivative D.T_pos.le G Gt)
    (t : Icc (0 : ℝ) D.T) (x : ℝ^3) (θ : ℝ) :
    k • rawInverse D (t, (x, θ))
      (linearPart (D.strain (t, (x, θ))) (slicedJet (Icc (0 : ℝ) D.T) W (t, (x, θ)))) =
      coordinateTime D k W Wt (t, (x, θ)) +
        rawLinear D (t, (x, θ)) (coordinate D k W (t, (x, θ))) := by
  have hf : D.F₁.field t x (D.FInv.field t x (W (t, (x, θ)))) =
      D.M.field t x (W (t, (x, θ))) := by
    rw [D.strain_equation, D.inverse_right]
  change k • rawInverse D (t, (x, θ))
      ((slicedJet (Icc (0 : ℝ) D.T) W (t, (x, θ))).2 timeDirection +
        D.strain (t, (x, θ)) (W (t, (x, θ)))) = _
  rw [G.slicedJet_temporal D.T_pos Gt hW, coordinateTime_formula]
  simp only [rawInverse, rawLinear, rawFrameTime, coordinate, Data.strain, Data.clamp_coe,
    smul_apply, comp_apply, map_smul, hf, map_add, smul_add, smul_smul, smul_sub]
  module

include G in
/-- The slow and fast advection terms, multiplied by `kF⁻¹`, give the transport and quadratic terms
of the lifted velocity. -/
private theorem normalized_nonlinear (k : ℝ)
    (t : Icc (0 : ℝ) D.T) (x : ℝ^3) (θ : ℝ) :
    k • rawInverse D (t, (x, θ))
      (slowAdvection (rawInverse D (t, (x, θ)))
          (slicedJet (Icc (0 : ℝ) D.T) W (t, (x, θ)))
          (slicedJet (Icc (0 : ℝ) D.T) W (t, (x, θ))) +
        k • fastAdvection (D.normalField (t, (x, θ)))
          (slicedJet (Icc (0 : ℝ) D.T) W (t, (x, θ)))
          (slicedJet (Icc (0 : ℝ) D.T) W (t, (x, θ)))) =
      transport D k⁻¹ (coordinate D k W) (t, (x, θ)) +
        algebraic D k⁻¹ (coordinate D k W) (t, (x, θ)) := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp [transport, algebraic, coordinate]
  let z : Domain := (t, (x, θ))
  let Z := coordinate D k W
  have hi : rawInverse D z (W z) = k⁻¹ • Z z := by
    dsimp [Z, coordinate]
    rw [smul_smul, inv_mul_cancel₀ hk, one_smul]
  have hs := normalized_spatial_derivative D G k hk t x θ (rawInverse D z (W z), 0)
  have ha := normalized_spatial_derivative D G k hk t x θ (0, 1)
  change k • rawInverse D z (fderiv ℝ (fun y ↦ W (t, y)) (x, θ)
      (rawInverse D z (W z), 0)) =
    rawInverse D z (fderiv ℝ (D.F.field t : ℝ^3 → ℝ^3 →L[ℝ] ℝ^3) x
      (rawInverse D z (W z)) (Z z)) + fderiv ℝ (fun y ↦ Z (t, y)) (x, θ)
      (rawInverse D z (W z), 0) at hs
  have he : (k⁻¹ • Z z, (0 : ℝ)) = k⁻¹ • (Z z, (0 : ℝ)) := by simp
  have hslow : k • rawInverse D z (fderiv ℝ (fun y ↦ W (t, y)) (x, θ)
      (rawInverse D z (W z), 0)) =
      k⁻¹ • rawInverse D z (fderiv ℝ (D.F.field t : ℝ^3 → ℝ^3 →L[ℝ] ℝ^3) x
        (Z z) (Z z)) + k⁻¹ • fderiv ℝ (fun y ↦ Z (t, y)) (x, θ) (Z z, 0) :=
    hs.trans (by simp only [hi, he, map_smul, smul_apply])
  simp only [map_zero, zero_apply, map_zero, zero_add] at ha
  have hfast : k • rawInverse D z
      (k • (⟪D.normalField z, W z⟫_ℝ • fderiv ℝ (fun y ↦ W (t, y)) (x, θ) (0, 1))) =
      ⟪D.m₀, Z z⟫_ℝ • fderiv ℝ (fun y ↦ Z (t, y)) (x, θ) (0, 1) := by
    calc
      _ = (k*⟪D.normalField z, W z⟫_ℝ) •
          (k • rawInverse D z (fderiv ℝ (fun y ↦ W (t, y)) (x, θ) (0, 1))) := by
        simp only [map_smul, smul_smul]
        congr 1
        ring
      _ = _ := by rw [← normal_coordinate D k W z, ha]
  change k • rawInverse D z
      ((slicedJet (Icc (0 : ℝ) D.T) W z).2 (spatialInjection (rawInverse D z (W z))) +
        k • (⟪D.normalField z, W z⟫_ℝ •
          (slicedJet (Icc (0 : ℝ) D.T) W z).2 angleDirection)) = _
  rw [slicedJet_space, slicedJet_angle, map_add, smul_add, hslow, hfast,
    transport_formula, algebraic_formula]
  simp only [rawFrame, Data.clamp_coe]
  abel

/-- The normalized momentum residual in lifted coordinates: time derivative, linear term, transport,
quadratic term and pressure. -/
theorem normalized_residual (k : ℝ) (hW : TimeDerivative D.T_pos.le G Gt)
    (p : ScalarField) (t : Icc (0 : ℝ) D.T) (x : ℝ^3) (θ : ℝ) :
    k • rawInverse D (t, (x, θ))
      (slicedMomentumResidual (Icc (0 : ℝ) D.T) k⁻¹
        (rawInverse D (t, (x, θ))) (D.strain (t, (x, θ))) (D.normalField (t, (x, θ)))
        W p (t, (x, θ))) =
      coordinateTime D k W Wt (t, (x, θ)) +
        rawLinear D (t, (x, θ)) (coordinate D k W (t, (x, θ))) +
        transport D k⁻¹ (coordinate D k W) (t, (x, θ)) +
        algebraic D k⁻¹ (coordinate D k W) (t, (x, θ)) +
        rawMetric D (t, (x, θ)) (coordinatePressure D k p (t, (x, θ))) := by
  have hl := normalized_linear D G Gt k hW t x θ
  have hn := normalized_nonlinear D G k t x θ
  have hp := normalized_pressure D k p (t, (x, θ))
  simp only [map_add, smul_add] at hl hn hp
  simp only [slicedMomentumResidual, inv_inv, map_add, smul_add]
  rw [hl]
  linear_combination (norm := module) hn + hp

end Fields
end Euler.PacketCoordinates
