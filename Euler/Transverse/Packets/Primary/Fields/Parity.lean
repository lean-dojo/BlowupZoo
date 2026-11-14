/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Transverse.Packets.Primary.Fields.Paths
public import Euler.Analysis.Cylinder.Endpoint.Parity
import Euler.Transverse.Packets.Parity

/-!
# Parity of the primary solution

Odd compact terminal data stay odd through the history and forward primary solves.

## Main results

* `Euler.TransversePacketPrimary.velocityPath_reflection_neg`: reflection maps the primary
  velocity path to its negative.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Sections 3.4 and 3.5.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.3, 1.4, 6.2, 7 and 9.
-/

public section

noncomputable section

namespace Euler.TransversePacketPrimary

open Set ContinuousLinearMap Euler.LpCylinderTranslation Euler.CylinderFieldReflection
  Euler.TransversePacketProvider Euler.TimeIntervalRestriction Euler.ElapsedTimePathGluing

variable {P : ℝ} [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} (τ : ℝ) (hτ : 0 < τ) (hτT : τ < D.T)
  (B : HistoryData (D.initial τ hτ hτT.le)) (Y : InitialData P D)
  (hSym : ∀ x, -x ∈ D.support ↔ x ∈ D.support)
  (hF : ∀ t x, D.F.field t (-x) = D.F.field t x)
  (hM : ∀ t x, D.M.field t (-x) = D.M.field t x)
  (hH : ∀ t x, B.H.field t (-x) = B.H.field t x)
  (hY : reflection P (Y.value : CylinderL2 P U) = -(Y.value : CylinderL2 P U))

include hF hM hH hY

/-- Reflection maps the forward initial data to its negative. -/
private theorem forwardInitial_reflection_neg :
    reflection P ((forwardInitial τ hτ hτT B Y).value : CylinderL2 P U) =
      -((forwardInitial τ hτ hτT B Y).value : CylinderL2 P U) :=
  B.coefficients.endpointCoordinate_odd P
    ((D.initial τ hτ hτT.le).frame_even (fun t x ↦ hF (initialInclusion D.T τ hτT.le t) x))
    ((D.initial τ hτ hτT.le).frameDerivative_even
      (fun t x ↦ hF (initialInclusion D.T τ hτT.le t) x)
      (fun t x ↦ hM (initialInclusion D.T τ hτT.le t) x))
    hH Y.value hY ⟨τ,hτ.le,le_rfl⟩

/-- Reflection maps the history-interval velocity to its negative. -/
private theorem pastVelocity_reflection_neg (t : Icc (0 : ℝ) τ) :
    reflection P (pastVelocity τ hτ hτT B Y t) = -pastVelocity τ hτ hτT B Y t :=
  B.coefficients.endpointVelocity_odd P
    ((D.initial τ hτ hτT.le).frame_even (fun s x ↦ hF (initialInclusion D.T τ hτT.le s) x))
    ((D.initial τ hτ hτT.le).frameDerivative_even
      (fun s x ↦ hF (initialInclusion D.T τ hτT.le s) x)
      (fun s x ↦ hM (initialInclusion D.T τ hτT.le s) x))
    hH Y.value hY t

include hSym

/-- Reflection maps the forward-interval velocity to its negative. -/
private theorem futureVelocity_reflection_neg (t : Icc (0 : ℝ) (D.T - τ)) :
    reflection P (futureVelocity τ hτ hτT B Y t) = -futureVelocity τ hτ hτT B Y t :=
  (zeroForcing (D.tail τ hτ.le hτT)).velocityPath_reflection_neg (forwardInitial τ hτ hτT B Y) hSym
    (fun s x ↦ hF (tailInclusion D.T τ hτ.le s) x)
    (fun s x ↦ hM (tailInclusion D.T τ hτ.le s) x)
    (by intro s x θ; simp only [Pi.zero_apply,neg_zero])
    (forwardInitial_reflection_neg τ hτ hτT B Y hF hM hH hY) t

/-- Reflection maps the velocity path to its negative. -/
theorem velocityPath_reflection_neg (t : Icc (0 : ℝ) D.T) :
    reflection P (velocityPath τ hτ hτT B Y t) = -velocityPath τ hτ hτT B Y t :=
  join_mem D.T τ hτ.le hτT.le _ _ (velocity_match τ hτ hτT B Y) {u | reflection P u = -u}
    (pastVelocity_reflection_neg τ hτ hτT B Y hF hM hH hY)
    (futureVelocity_reflection_neg τ hτ hτT B Y hSym hF hM hH hY) t

end Euler.TransversePacketPrimary
