/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Transverse.Packets.Parity
import Euler.Analysis.Cylinder.Scalar.Parity

/-!
# Parity of the transverse pressure

When the velocity is odd, the normalized pressure of (3.29) is even.

## Main definitions

* `Forcing.normalResidualField`: the normal residual of the forcing and the velocity.

## Main results

* `Forcing.normalResidualField_odd`: the normal residual is odd.
* `Forcing.scalar_even`: the pressure `π` is even.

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

open Set ContinuousLinearMap InnerProductSpace Euler.PacketProfileRecursion
  Euler.CylinderFieldReflection Euler.LpCylinderTranslation Euler.CylinderScalarPrimitive

namespace Forcing

variable {P : ℝ} [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} {raw : VectorField} (G : Forcing P D raw) (I : InitialData P D)

/-- The normal residual `(m·f − 2m·MA)/‖m‖²` of the forcing and the velocity. -/
abbrev normalResidualField := Euler.SourceCylinderClassical.normalResidual
  P D.support D.support_measurable D.support_compact D.T D.T_pos.le
  D.frame D.frameDerivative D.frameLower D.frameLower_pos D.frame_lower G.path I.value
  G.path_orbit I.orbit D.M D.normal

/-- Pointwise formula for the normal residual. -/
private theorem normalResidualField_formula (t : Icc (0 : ℝ) D.T) (x : ℝ^3) (θ : ℝ) :
    G.normalResidualField I t (x,(θ : AddCircle P)) =
      (⟪D.normal.field t x,raw (t,(x,θ))⟫_ℝ -
        2*⟪D.normal.field t x, D.M.field t x (G.vector I (t, (x, θ)))⟫_ℝ) /
          ‖D.normal.field t x‖ ^ 2 := by
  simp only [normalResidualField,Euler.SourceCylinderClassical.normalResidual,
    vector,Data.clamp_coe,G.raw_eq]

variable (hSym : ∀ x, -x ∈ D.support ↔ x ∈ D.support)
  (hF : ∀ t x, D.F.field t (-x) = D.F.field t x)
  (hM : ∀ t x, D.M.field t (-x) = D.M.field t x)
  (hraw : ∀ (t : Icc (0 : ℝ) D.T) x θ, raw (t, (-x, -θ)) = -raw (t, (x, θ)))
  (hinit : reflection P (I.value : CylinderL2 P U) = -(I.value : CylinderL2 P U))

include hSym hF hM hraw hinit in
/-- The normal residual field is odd under the joint spatial and angular reflection. -/
private theorem normalResidualField_odd (t : Icc (0 : ℝ) D.T) (x : ℝ^3) (θ : ℝ) :
    G.normalResidualField I t (-x,((-θ : ℝ) : AddCircle P)) =
      -G.normalResidualField I t (x,(θ : AddCircle P)) := by
  rw [G.normalResidualField_formula,G.normalResidualField_formula,
    D.normal_even hF,hM,hraw,G.vector_odd I hSym hF hM hraw hinit]
  simp only [map_neg,inner_neg_right]
  ring

include hSym hF hM hraw hinit in
/-- The pressure `π` is even under the joint spatial and angular reflection. -/
theorem scalar_even (t : Icc (0 : ℝ) D.T) (x : ℝ^3) (θ : ℝ) :
    G.scalar I (t,(-x,-θ)) = G.scalar I (t,(x,θ)) := by
  unfold scalar
  simp only [Data.clamp_coe]
  exact classicalPrimitive_joint_even P (G.normalResidualField I t) _ _
    (G.normalResidualField_odd I hSym hF hM hraw hinit t) x θ

end Forcing

end Euler.TransversePacketProvider
