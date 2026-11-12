/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Cylinder.Dirichlet.Symmetry.Parity
import Euler.Analysis.Cylinder.Scalar.Parity

import Euler.Transverse.Packets.Pressure.Parity
public import Euler.Transverse.Packets.Joined.Corrector.Support
import Euler.Packets.Cylinder.Parity.Basic

/-!
# Parity of the joined solution

For odd forcing and even coefficients, the history inverse and its normalized pressure have the
joint parity used by the recursion. The same holds for the joined velocity, pressure and curl
corrector.

## Main results

* `Euler.TransversePacketProvider.HistoryData.field_odd`,
  `Euler.TransversePacketProvider.HistoryData.pressureField_even`: parity of the history.
* `Euler.TransversePacketJoin.vector_odd`: the joined velocity `A` is odd.
* `Euler.TransversePacketJoin.scalar_even`: the joined pressure `π` is even.
* `Euler.TransversePacketJoin.curlCorrector_odd`: the curl corrector `C_A` is odd.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Sections 3.4 and 3.5.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.3, 1.4, 6.2, 7 and 9.
-/

public section

noncomputable section

namespace Euler.TransversePacketProvider.HistoryData

open Set ContinuousLinearMap InnerProductSpace Euler.LpCylinderTranslation Euler.CylinderSmoothOrbit
  Euler.CylinderFieldReflection Euler.PacketProfileRecursion Euler.CylinderScalarPrimitive
  Euler.MetricTransport

variable {P : ℝ} [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} (B : HistoryData D) {raw : VectorField} (G : Forcing P D raw)
  (hF : ∀ t x, D.F.field t (-x) = D.F.field t x)
  (hM : ∀ t x, D.M.field t (-x) = D.M.field t x)
  (hH : ∀ t x, B.H.field t (-x) = B.H.field t x)
  (hraw : ∀ (t : Icc (0 : ℝ) D.T) x θ, raw (t, (-x, -θ)) = -raw (t, (x, θ)))

include hF hM hH hraw

/-- Reflection maps the coordinate path to its negative. -/
private theorem coordinatePath_reflection_neg (t : Icc (0 : ℝ) D.T) :
    reflection P (B.coordinatePath G t) = -B.coordinatePath G t :=
  B.coefficients.velocityPath_odd P (D.frame_even hF) (D.frameDerivative_even hF hM) hH
    (forcingPath G) (G.path_reflection_neg hraw) t

/-- The velocity path of the forward provider changes sign under reflection. -/
private theorem velocityPath_reflection_neg (t : Icc (0 : ℝ) D.T) :
    reflection P (B.velocityPath G t) = -B.velocityPath G t :=
  B.coefficients.physicalVelocity_odd P (D.frame_even hF) (D.frameDerivative_even hF hM) hH
    (forcingPath G) (G.path_reflection_neg hraw) t

/-- The pointwise velocity field is odd under the joint spatial and angular reflection. -/
theorem field_odd (t : Icc (0 : ℝ) D.T) (x : ℝ^3) (θ : ℝ) :
    B.field G t (-x,((-θ : ℝ) : AddCircle P)) = -B.field G t (x,(θ : AddCircle P)) := by
  have he := representative_of_reflection P (B.velocityPath G t) (B.field G t)
    (B.field_ae G t) (smoothField_continuous P _ (B.field_smooth G t)) (-1)
    (by simpa only [neg_one_smul] using B.velocityPath_reflection_neg G hF hM hH hraw t)
    (x,(θ : AddCircle P))
  simpa only [Prod.neg_mk,AddCircle.coe_neg,neg_one_smul] using he

/-- The normal residual is odd under the joint spatial and angular reflection. -/
private theorem normalResidual_odd (t : Icc (0 : ℝ) D.T) (x : ℝ^3) (θ : ℝ) :
    B.normalResidual G t (-x,((-θ : ℝ) : AddCircle P)) =
      -B.normalResidual G t (x,(θ : AddCircle P)) := by
  have hf : forceField G t (-x,((-θ : ℝ) : AddCircle P)) =
      -forceField G t (x,(θ : AddCircle P)) := by
    change pointField P (forcingPath G) G.path_orbit t (-x,((-θ : ℝ) : AddCircle P)) =
      -pointField P (forcingPath G) G.path_orbit t (x,(θ : AddCircle P))
    rw [← G.raw_eq t (-x) (-θ),← G.raw_eq t x θ]
    exact hraw t x θ
  change (⟪D.normal.field t (-x),forceField G t (-x,((-θ : ℝ) : AddCircle P))⟫_ℝ-
    2*⟪D.normal.field t (-x),D.M.field t (-x) (B.field G t (-x,((-θ : ℝ) : AddCircle P)))⟫_ℝ)/
    ‖D.normal.field t (-x)‖^2 = _
  rw [D.normal_even hF,hM,hf,B.field_odd G hF hM hH hraw]
  simp only [map_neg,inner_neg_right,normalResidual]
  ring

/-- The pressure field is even under the joint spatial and angular reflection. -/
private theorem pressureField_even (t : Icc (0 : ℝ) D.T) (x : ℝ^3) (θ : ℝ) :
    B.pressureField G t (-x,((-θ : ℝ) : AddCircle P)) =
      B.pressureField G t (x,(θ : AddCircle P)) :=
  classicalPrimitive_joint_even P (B.normalResidual G t) (B.normalResidual_continuous G t)
    (B.normalResidual_mean_zero G t) (B.normalResidual_odd G hF hM hH hraw t) x θ

end Euler.TransversePacketProvider.HistoryData

/-! ## Parity of the joined inverse, pressure and corrector -/

namespace Euler.TransversePacketJoin

open Set ContinuousLinearMap Euler.LpCylinderTranslation Euler.CylinderFieldReflection
  Euler.PacketProfileRecursion Euler.TransversePacketProvider Euler.TimeIntervalRestriction
  Euler.ElapsedTimePathGluing

variable {P : ℝ} [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} (τ : ℝ) (hτ : 0 < τ) (hτT : τ < D.T)
  (B : HistoryData (D.initial τ hτ hτT.le)) {raw : VectorField} (G : Forcing P D raw)
  (hSym : ∀ x, -x ∈ D.support ↔ x ∈ D.support)
  (hF : ∀ t x, D.F.field t (-x) = D.F.field t x)
  (hM : ∀ t x, D.M.field t (-x) = D.M.field t x)
  (hH : ∀ t x, B.H.field t (-x) = B.H.field t x)
  (hraw : ∀ (t : Icc (0 : ℝ) D.T) x θ, raw (t, (-x, -θ)) = -raw (t, (x, θ)))

include hF hM hH hraw

/-- Reflection maps the forward initial data to its negative. -/
private theorem forwardInitial_reflection_neg :
    reflection P ((forwardInitial τ hτ hτT B G).value : CylinderL2 P U) =
      -((forwardInitial τ hτ hτT B G).value : CylinderL2 P U) :=
  B.coordinatePath_reflection_neg (G.initial τ hτ hτT.le)
    (fun t x ↦ hF (initialInclusion D.T τ hτT.le t) x)
    (fun t x ↦ hM (initialInclusion D.T τ hτT.le t) x) hH
    (fun t x θ ↦ hraw (initialInclusion D.T τ hτT.le t) x θ) ⟨τ,hτ.le,le_rfl⟩

include hSym

/-- Reflection maps the forward-interval velocity to its negative. -/
private theorem futureVelocity_reflection_neg (t : Icc (0 : ℝ) (D.T - τ)) :
    reflection P (futureVelocity τ hτ hτT B G t) = -futureVelocity τ hτ hτT B G t :=
  (G.tail τ hτ.le hτT).velocityPath_reflection_neg (forwardInitial τ hτ hτT B G) hSym
    (fun s x ↦ hF (tailInclusion D.T τ hτ.le s) x)
    (fun s x ↦ hM (tailInclusion D.T τ hτ.le s) x)
    (fun s x θ ↦ hraw (tailInclusion D.T τ hτ.le s) x θ)
    (forwardInitial_reflection_neg τ hτ hτT B G hF hM hH hraw) t

/-- The joined velocity path changes sign under reflection. -/
private theorem velocityPath_reflection_neg (t : Icc (0 : ℝ) D.T) :
    reflection P (velocityPath τ hτ hτT B G t) = -velocityPath τ hτ hτT B G t := by
  apply join_mem D.T τ hτ.le hτT.le _ _ (velocity_match τ hτ hτT B G)
    {u | reflection P u = -u} _ _ t
  · exact B.velocityPath_reflection_neg (G.initial τ hτ hτT.le)
      (fun s x ↦ hF (initialInclusion D.T τ hτT.le s) x)
      (fun s x ↦ hM (initialInclusion D.T τ hτT.le s) x) hH
      (fun s x θ ↦ hraw (initialInclusion D.T τ hτT.le s) x θ)
  · exact futureVelocity_reflection_neg τ hτ hτT B G hSym hF hM hH hraw

/-- The velocity field `A` is odd under the joint spatial and angular reflection. -/
theorem vector_odd (t : Icc (0 : ℝ) D.T) (x : ℝ^3) (θ : ℝ) :
    vector τ hτ hτT B G (t,(-x,-θ)) = -vector τ hτ hτT B G (t,(x,θ)) :=
  (vectorField τ hτ hτT B G).raw_odd_of_reflection_neg t
    (velocityPath_reflection_neg τ hτ hτT B G hSym hF hM hH hraw t) x θ

/-- The pressure `π` is even under the joint spatial and angular reflection. -/
theorem scalar_even (t : Icc (0 : ℝ) D.T) (x : ℝ^3) (θ : ℝ) :
    scalar τ hτ hτT B G (t,(-x,-θ)) = scalar τ hτ hτT B G (t,(x,θ)) := by
  by_cases ht : (t : ℝ) ≤ τ
  · let th : Icc (0 : ℝ) τ := ⟨t,t.property.1,ht⟩
    rw [scalar_left τ hτ hτT B G th (-x) (-θ),scalar_left τ hτ hτT B G th x θ]
    exact B.pressureField_even (G.initial τ hτ hτT.le)
      (fun s x ↦ hF (initialInclusion D.T τ hτT.le s) x)
      (fun s x ↦ hM (initialInclusion D.T τ hτT.le s) x) hH
      (fun s x θ ↦ hraw (initialInclusion D.T τ hτT.le s) x θ) th x θ
  · let tr : Icc τ D.T := ⟨t,(not_le.mp ht).le,t.property.2⟩
    let tf : Icc (0 : ℝ) (D.T-τ) :=
      ⟨(t : ℝ)-τ,sub_nonneg.mpr tr.property.1,sub_le_sub_right t.property.2 τ⟩
    rw [scalar_right τ hτ hτT B G tr (-x) (-θ),scalar_right τ hτ hτT B G tr x θ]
    exact (G.tail τ hτ.le hτT).scalar_even (forwardInitial τ hτ hτT B G) hSym
      (fun s x ↦ hF (tailInclusion D.T τ hτ.le s) x)
      (fun s x ↦ hM (tailInclusion D.T τ hτ.le s) x)
      (fun s x θ ↦ hraw (tailInclusion D.T τ hτ.le s) x θ)
      (forwardInitial_reflection_neg τ hτ hτT B G hF hM hH hraw) tf x θ

/-- The curl corrector `C_A` is odd under the joint spatial and angular reflection. -/
theorem curlCorrector_odd (t : Icc (0 : ℝ) D.T) (x : ℝ^3) (θ : ℝ) :
    D.curlCorrector P (vector τ hτ hτT B G) (t,(-x,-θ)) =
      -D.curlCorrector P (vector τ hτ hτT B G) (t,(x,θ)) := by
  apply D.curlCorrector_odd P (vector τ hτ hτT B G) t
  · simpa only [Data.clamp_coe] using D.inverse_even hF t
  · exact (vectorField τ hτ hτT B G).raw_smooth t
  · exact vector_periodic τ hτ hτT B G t
  · exact vector_mean_zero τ hτ hτT B G t
  · exact vector_odd τ hτ hτT B G hSym hF hM hH hraw t

end Euler.TransversePacketJoin
