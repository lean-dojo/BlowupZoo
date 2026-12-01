/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Transverse.Source.Cylinder.Parity
import Euler.Packets.Cylinder.Parity.Basic
public import Euler.Transverse.Packets.Corrector.Parity

/-!
# Parity of the transverse velocity and corrector

For odd forcing and even coefficients, the velocity and its corrector are jointly odd in
`(y, θ)`. An even deformation gives an even frame, inverse and normal.

## Main definitions

* `Forcing.forcingField`: the forcing as a cylinder field.

## Main results

* `Data.frame_even`, `Data.frameDerivative_even`, `Data.inverse_even`, `Data.normal_even`:
  parity of the geometry.
* `Forcing.vector_odd`: the velocity `A` is odd.
* `Forcing.corrector_odd_of_data`: the corrector is odd.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Sections 3.4 and 3.5.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.3, 1.4, 6.2, 7 and 9.
-/

public section

noncomputable section

namespace Euler.TransversePacketProvider

open Set ContinuousLinearMap Euler.PacketProfileRecursion Euler.PacketCylinderField
  Euler.LpCylinderTranslation Euler.LpCylinderPaths Euler.CylinderFieldReflection
  Euler.TransverseBoundedFrame

namespace Data

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] (D : Data U)

/-- An even deformation gives an even frame. -/
theorem frame_even (hF : ∀ t x, D.F.field t (-x) = D.F.field t x)
    (t : Icc (0 : ℝ) D.T) (x : ℝ^3) : D.frame.field t (-x) = D.frame.field t x := by
  apply ContinuousLinearMap.ext
  intro v
  simp only [frame,coefficient_apply,hF]

/-- Even deformation and strain give an even frame derivative. -/
theorem frameDerivative_even (hF : ∀ t x, D.F.field t (-x) = D.F.field t x)
    (hM : ∀ t x, D.M.field t (-x) = D.M.field t x)
    (t : Icc (0 : ℝ) D.T) (x : ℝ^3) : D.frameDerivative.field t (-x) =
    D.frameDerivative.field t x := by
  rw [D.frame_strain,D.frame_strain,hM,D.frame_even hF]

/-- An even deformation has an even inverse. -/
theorem inverse_even (hF : ∀ t x, D.F.field t (-x) = D.F.field t x)
    (t : Icc (0 : ℝ) D.T) (x : ℝ^3) : D.FInv.field t (-x) = D.FInv.field t x := by
  apply ContinuousLinearMap.ext
  intro v
  calc
    D.FInv.field t (-x) v = D.FInv.field t (-x) (D.F.field t x (D.FInv.field t x v)) := by
      rw [D.inverse_right]
    _ = D.FInv.field t (-x) (D.F.field t (-x) (D.FInv.field t x v)) := by rw [hF]
    _ = D.FInv.field t x v := D.inverse_left t (-x) _

/-- An even deformation gives an even normal. -/
theorem normal_even (hF : ∀ t x, D.F.field t (-x) = D.F.field t x)
    (t : Icc (0 : ℝ) D.T) (x : ℝ^3) : D.normal.field t (-x) = D.normal.field t x := by
  change (D.FInv.field t (-x)).adjoint D.m₀ = (D.FInv.field t x).adjoint D.m₀
  rw [D.inverse_even hF]

end Data

namespace Forcing

variable {P : ℝ} [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} {raw : VectorField} (G : Forcing P D raw) (I : InitialData P D)

/-- The forcing as a cylinder field. -/
@[expose] def forcingField : Field P D.T raw where
  path := includePath P D.support D.support_measurable G.path
  orbit := G.path_orbit
  raw_eq := G.raw_eq

omit [CompleteSpace U] in
/-- Odd raw forcing gives a forcing path that changes sign under reflection. -/
theorem path_reflection_neg
    (hraw : ∀ (t : Icc (0 : ℝ) D.T) x θ, raw (t, (-x, -θ)) = -raw (t, (x, θ)))
    (t : Icc (0 : ℝ) D.T) :
    reflection P (G.path t : CylinderL2 P ℝ^3) = -(G.path t : CylinderL2 P ℝ^3) :=
  G.forcingField.reflection_neg_of_raw_odd t (hraw t)

variable (hSym : ∀ x, -x ∈ D.support ↔ x ∈ D.support)
  (hF : ∀ t x, D.F.field t (-x) = D.F.field t x)
  (hM : ∀ t x, D.M.field t (-x) = D.M.field t x)
  (hraw : ∀ (t : Icc (0 : ℝ) D.T) x θ, raw (t, (-x, -θ)) = -raw (t, (x, θ)))
  (hinit : reflection P (I.value : CylinderL2 P U) = -(I.value : CylinderL2 P U))

include hSym hF hM hraw hinit in
/-- Reflection maps the velocity path to its negative. -/
theorem velocityPath_reflection_neg (t : Icc (0 : ℝ) D.T) :
    reflection P (G.fullVelocityPath I t) = -G.fullVelocityPath I t :=
  Euler.SourceCylinderParity.velocity_reflection_neg P D.support D.support_measurable hSym
    D.T D.T_pos.le D.frame D.frameDerivative D.frameLower D.frameLower_pos D.frame_lower
    (D.frame_even hF) (D.frameDerivative_even hF hM) G.path I.value
        (G.path_reflection_neg hraw) hinit t

include hSym hF hM hraw hinit in
/-- The velocity field `A` is odd under the joint spatial and angular reflection. -/
theorem vector_odd (t : Icc (0 : ℝ) D.T) (x : ℝ^3) (θ : ℝ) :
    G.vector I (t,(-x,-θ)) = -G.vector I (t,(x,θ)) :=
  (G.vectorField I).raw_odd_of_reflection_neg t
    (G.velocityPath_reflection_neg I hSym hF hM hraw hinit t) x θ

include hSym hF hM hraw hinit in
/-- The corrector is odd under the joint spatial and angular reflection. -/
theorem corrector_odd_of_data (t : Icc (0 : ℝ) D.T) (x : ℝ^3) (θ : ℝ) :
    G.corrector I (t,(-x,-θ)) = -G.corrector I (t,(x,θ)) :=
  G.corrector_odd I t (D.inverse_even hF t) (G.vector_odd I hSym hF hM hraw hinit t) x θ

end Forcing
end Euler.TransversePacketProvider
