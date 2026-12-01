/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Transverse.Packets.Joined.Corrector.Basic
import Euler.Analysis.Cylinder.Support.Local

/-!
# Support and mean of the joined corrector

The paths of `Q_A` and `C_A` are supported in the spatial support of the data, and the joined
corrector vanishes outside it.

## Main results

* `Euler.TransversePacketJoin.potentialPath_supported`,
  `Euler.TransversePacketJoin.correctorPath_supported`: support of the paths.
* `Euler.TransversePacketJoin.corrector_zero_outside`: the corrector vanishes outside the support.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Sections 3.4 and 3.5.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.3, 1.4, 6.2, 7 and 9.
-/

public section

noncomputable section

namespace Euler.TransversePacketJoin

open Set ContinuousLinearMap Euler.LpCylinderPaths Euler.CylinderLocalSupport
  Euler.PacketProfileRecursion Euler.TransversePacketProvider

variable {P : ℝ} [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} (τ : ℝ) (hτ : 0 < τ) (hτT : τ < D.T)
  (B : HistoryData (D.initial τ hτ hτT.le)) {raw : VectorField} (G : Forcing P D raw)

/-- At each time, the vector-potential path `Q_A` is supported in the spatial support of the
data. -/
private theorem potentialPath_supported (t : Icc (0 : ℝ) D.T) :
    potentialPath τ hτ hτT B G t ∈ Supported P ℝ^3 D.support D.support_measurable :=
  Euler.CylinderLocalSupport.potentialPath_supported P D.support D.support_measurable
    (velocityPath τ hτ hτT B G) D.potentialCoefficientPath (velocityPath_supported τ hτ hτT B G) t

/-- At each time, the curl-corrector path `C_A` is supported in the spatial support of the data. -/
private theorem correctorPath_supported (t : Icc (0 : ℝ) D.T) :
    correctorPath τ hτ hτT B G t ∈ Supported P ℝ^3 D.support D.support_measurable :=
  slowCurlPath_supported P D.support D.support_measurable (potentialPath τ hτ hτT B G)
    (potentialPath_orbit τ hτ hτT B G) D.FInv.field D.support_compact.isClosed
    (potentialPath_supported τ hτ hτT B G) t

/-- The corrector field vanishes outside the spatial support of the data. -/
theorem corrector_zero_outside (t : ℝ) (x : ℝ^3) (hx : x ∉ D.support) (θ : ℝ) :
    corrector τ hτ hτT B G (t,(x,θ)) = 0 :=
  pointField_zero_outside P D.support D.support_measurable (correctorPath τ hτ hτT B G)
    (correctorPath_orbit τ hτ hτT B G) D.support_compact.isClosed
    (correctorPath_supported τ hτ hτT B G) (D.clamp t) (x,(θ : AddCircle P)) hx

end Euler.TransversePacketJoin
