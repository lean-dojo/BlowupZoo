/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Packets.Flow.ContinuousInverse

public import Euler.Packets.Exact.Physical.Euler

/-!
# Eulerian fields of the exact packet

The exact physical velocity and scalar pressure agree pointwise with their
constructed smooth `L²` representatives read on the cylinder graph. The
velocity is `κ F` applied to the packet velocity, the pressure gradient is
`κ F⁻ᵀ` applied to the packet pressure, and the pressure is smooth in
space.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.6.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.5 and 10.
-/

public section

noncomputable section

namespace Euler.PacketPhysicalTransform

open Set Euler.AllOrderCorrectionData Euler.AllOrderDriftCorrection
  Euler.PacketCorrectionCoefficients Euler.GraphPressurePotential Euler.LiftedGradientSpace
  Euler.PacketInverseFlowGevrey
open scoped ContDiff Gradient

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  (D : Euler.TransversePacketProvider.Data U) {P : ℝ} [Fact (0 < P)]
  {κ : ℝ} {hκ : |κ| ≤ 1} {Z R : FieldTower P D.T}
  {B : Budget P D.T_pos (correctionData D P κ hκ Z R)}
  (S : ExactLiftedPacket P D.T_pos (correctionData D P κ hκ Z R) B)

/-- The physical velocity of the exact packet is `κ F` applied to its smooth
velocity field on the cylinder graph over `Y`. -/
theorem exact_physicalVelocity_eq (k : ℝ)
    (F : ℝ × ℝ^3 → ℝ^3 →L[ℝ] ℝ^3) (Y : ℝ × ℝ^3 → ℝ^3)
    (hF : ∀ (t : Icc (0 : ℝ) D.T) x, F (t, x) = D.F.field t x)
    (t : Icc (0 : ℝ) D.T) (x : ℝ^3) :
    physicalVelocity κ k D.m₀ F S.rawVelocity Y (t, x) =
      κ • D.F.field t (Y (t, x))
        (S.velocity.pointField t (cylinderGraph P k D.m₀ (Y (t, x)))) := by
  simp only [physicalVelocity, inverseCoordinates, graphVelocity, spaceTimeGraph_apply,
    ExactLiftedPacket.rawVelocity, FieldTower.rawField, projIcc_of_mem D.T_pos.le t.property,
    hF, cylinderGraph, coveringMap]

variable (X Y : Icc (0 : ℝ) D.T → ℝ^3 → ℝ^3)
  (hX : ∀ t x, HasFDerivAt (X t) (D.F.field t x) x)
  (hXY : ∀ t, Function.RightInverse (Y t) (X t))
  (hY : Continuous (Function.uncurry Y))

include hX hXY hY in
/-- The gradient of the scalar physical pressure is `κ F⁻ᵀ` applied to the
smooth pressure field on the cylinder graph over `Y`. -/
theorem exact_physicalPressure_gradient (k : ℝ) (hk : k * κ = 1)
    (Yraw : ℝ × ℝ^3 → ℝ^3)
    (hYraw : ∀ (t : Icc (0 : ℝ) D.T) x, Yraw (t, x) = Y t x)
    (t : Icc (0 : ℝ) D.T) (x : ℝ^3) :
    ∇ (fun y ↦ physicalPressure (S.rawGraphPotential k) Yraw (t, y)) x =
      κ • (D.FInv.field t (Y t x)).adjoint
        (S.pressure.pointField t (cylinderGraph P k D.m₀ (Y t x))) := by
  have he : (fun y ↦ physicalPressure (S.rawGraphPotential k) Yraw (t, y)) =
      S.graphPotential k t ∘ Y t := by
    funext y
    simp only [physicalPressure, inverseCoordinates, ExactLiftedPacket.rawGraphPotential,
      projIcc_of_mem D.T_pos.le t.property, Function.comp_def, hYraw]
  rw [he, Euler.Lagrangian.gradient_pullback _ _ _ _
    (continuousInverse_hasFDerivAt D X Y hX hXY hY t x)
    ((S.graphPotential_smooth k hk t).differentiable (by simp) (Y t x)),
    S.graphPotential_gradient k hk t (Y t x), map_smul]
  rfl

include hX hXY hY in
/-- The scalar physical pressure is smooth in space at each time. -/
theorem exact_physicalPressure_smooth (k : ℝ) (hk : k * κ = 1)
    (Yraw : ℝ × ℝ^3 → ℝ^3)
    (hYraw : ∀ (t : Icc (0 : ℝ) D.T) x, Yraw (t, x) = Y t x)
    (t : Icc (0 : ℝ) D.T) :
    ContDiff ℝ ∞ (fun y ↦ physicalPressure (S.rawGraphPotential k) Yraw (t, y)) := by
  have he : (fun y ↦ physicalPressure (S.rawGraphPotential k) Yraw (t, y)) =
      S.graphPotential k t ∘ Y t := by
    funext y
    simp only [physicalPressure, inverseCoordinates, ExactLiftedPacket.rawGraphPotential,
      projIcc_of_mem D.T_pos.le t.property, Function.comp_def, hYraw]
  rw [he]
  exact (S.graphPotential_smooth k hk t).comp (continuousInverse_contDiff D X Y hX hXY hY t)

end Euler.PacketPhysicalTransform
