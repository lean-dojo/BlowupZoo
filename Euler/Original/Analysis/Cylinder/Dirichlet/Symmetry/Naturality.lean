/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Original.Analysis.Cylinder.Dirichlet.Data
import Euler.Original.Transverse.Fixed.Evolution.Naturality
import Euler.Analysis.Hilbert.GramNaturality
public import Euler.Analysis.Cylinder.Translation.Adjoint

/-!
# Spatial intertwiners for the cylinder history

If bounded maps `A` and `B` intertwine two sets of history coefficients, then the history inverses
intertwine as well: velocities and accelerations transform by `A`, and physical fields by `B`. These
are consequences of the variational inverse and the Gram inverse. The support and translation lemmas
discharge the coefficient identities for their spatial maps.

## Main results

* `velocityPath_intertwines`: the continuous velocities intertwine at every time
* `continuousVelocity_intertwines`: the continuous velocities of continuous forcing intertwine
* `accelerationPath_intertwines`: the accelerations intertwine
* `physicalVelocity_intertwines`: the physical velocities intertwine
* `physicalDerivative_intertwines`: the physical derivatives intertwine

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.CylinderDirichlet.Coefficients

open Set MeasureTheory ContinuousLinearMap InnerProductSpace Euler.TimeLp
  Euler.LpCylinderTranslation Euler.TimeLpBoundedMap Euler.TransverseGramInverse

variable (P : ℝ) [Fact (0 < P)] {T : ℝ} {U V E F : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  (D : Coefficients T U E) (G : Coefficients T V F)
  (A : CylinderL2 P U →L[ℝ] CylinderL2 P V)
  (B : CylinderL2 P E →L[ℝ] CylinderL2 P F)
  (hQ : ∀ t u, G.frame P t (A u) = B (D.frame P t u))
  (hQ₁ : ∀ t u, G.frameDerivative P t (A u) = B (D.frameDerivative P t u))
  (hback : ∀ t v, D.frame P t (A.adjoint v) = B.adjoint (G.frame P t v))
  (hback₁ : ∀ t v, D.frameDerivative P t (A.adjoint v) = B.adjoint (G.frameDerivative P t v))
  (hH : ∀ t u, G.hessian P t (B u) = B (D.hessian P t u))

include hQ hQ₁ hback hback₁ hH

/-- The continuous velocities intertwine at every time. -/
theorem velocityPath_intertwines (f : TimeLp T (CylinderL2 P E)) (t : Icc (0 : ℝ) T) :
    G.velocityPath P (timeLift T B f) t = A (D.velocityPath P f t) :=
  Euler.FixedFrameNaturality.velocityPath_intertwines T D.time_pos.le A B
    (D.frame P) (D.frameDerivative P) (G.frame P) (G.frameDerivative P) (D.hessian P) (G.hessian P)
    D.lower D.lower_pos (D.frame_lower P) G.lower G.lower_pos (G.frame_lower P)
    (D.frame_derivative P) (G.frame_derivative P) D.potential G.potential
    D.potential_nonneg G.potential_nonneg (D.hessian_upper P) (G.hessian_upper P)
    D.small G.small hQ hQ₁ hback hback₁ hH f t

/-- The continuous velocities of continuous forcing intertwine. -/
theorem continuousVelocity_intertwines (f : C(Icc (0 : ℝ) T, CylinderL2 P E)) (t : Icc (0 : ℝ) T) :
    G.velocityPath P (pathLp T G.time_pos.le (B.compLeftContinuous ℝ (Icc (0 : ℝ) T) f)) t =
      A (D.velocityPath P (pathLp T D.time_pos.le f) t) := by
  rw [pathLp_timeLift]
  exact D.velocityPath_intertwines P G A B hQ hQ₁ hback hback₁ hH _ t

/-- The accelerations intertwine. -/
theorem accelerationPath_intertwines (f : C(Icc (0 : ℝ) T, CylinderL2 P E)) (t : Icc (0 : ℝ) T) :
    G.accelerationPath P (B.compLeftContinuous ℝ (Icc (0 : ℝ) T) f) t =
      A (D.accelerationPath P f t) := by
  change gramInverse (G.frame P t) G.lower G.lower_pos (G.frame_lower P t)
    ((G.frame P t).adjoint (B (f t)-(2 : ℝ) • G.frameDerivative P t
      (G.velocityPath P (pathLp T G.time_pos.le (B.compLeftContinuous ℝ (Icc (0 : ℝ) T) f)) t))) = _
  rw [continuousVelocity_intertwines P D G A B hQ hQ₁ hback hback₁ hH]
  exact Euler.GramNaturality.acceleration_intertwines A B
    (D.frame P t) (D.frameDerivative P t) (G.frame P t) (G.frameDerivative P t)
    D.lower D.lower_pos (D.frame_lower P t) G.lower G.lower_pos (G.frame_lower P t)
    (hQ t) (hQ₁ t) (hback t) (f t) (D.velocityPath P (pathLp T D.time_pos.le f) t)

/-- The physical velocities intertwine. -/
theorem physicalVelocity_intertwines (f : C(Icc (0 : ℝ) T, CylinderL2 P E)) (t : Icc (0 : ℝ) T) :
    G.physicalVelocity P (B.compLeftContinuous ℝ (Icc (0 : ℝ) T) f) t =
      B (D.physicalVelocity P f t) := by
  change G.frame P t
    (G.velocityPath P (pathLp T G.time_pos.le (B.compLeftContinuous ℝ (Icc (0 : ℝ) T) f)) t) = _
  rw [continuousVelocity_intertwines P D G A B hQ hQ₁ hback hback₁ hH,hQ]
  rfl

/-- The physical derivatives intertwine. -/
theorem physicalDerivative_intertwines (f : C(Icc (0 : ℝ) T, CylinderL2 P E)) (t : Icc (0 : ℝ) T) :
    G.physicalDerivative P (B.compLeftContinuous ℝ (Icc (0 : ℝ) T) f) t =
      B (D.physicalDerivative P f t) := by
  change G.frameDerivative P t
      (G.velocityPath P (pathLp T G.time_pos.le (B.compLeftContinuous ℝ (Icc (0 : ℝ) T) f)) t)+
    G.frame P t (G.accelerationPath P (B.compLeftContinuous ℝ (Icc (0 : ℝ) T) f) t) = _
  rw [continuousVelocity_intertwines P D G A B hQ hQ₁ hback hback₁ hH,
    accelerationPath_intertwines P D G A B hQ hQ₁ hback hback₁ hH,hQ₁,hQ,← map_add]
  rfl

end Euler.CylinderDirichlet.Coefficients
