/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Cylinder.Jets.Spatial
public import Euler.Packets.Cylinder.Field.Algebra.Advection
public import Euler.Packets.Coefficients.Basic

/-!
# Field witnesses for the jet expressions

The slow and fast advection of two spatial jet fields, the slow pressure term and the linear part
`A_t + M A` of (3.29) are field witnesses. The linear part uses the `L²` time derivative of the
old corrector.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.4.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 6.2 and 7.
-/

public section

noncomputable section

namespace Euler.PacketCylinderField

open Set ContinuousLinearMap InnerProductSpace Euler.PacketPointJets Euler.PacketProfileRecursion
open scoped ContDiff

namespace SpatialJetField

variable {P T : ℝ} [Fact (0 < P)] {J K : Domain → VectorJet}

/-- The slow advection of two spatial jet fields. -/
@[expose] def slowAdvection {inverse : Domain → ℝ^3 →L[ℝ] ℝ^3}
    (A : Coefficient T inverse) (G : SpatialJetField P T J) (H : SpatialJetField P T K) :
    Field P T (fun z ↦ Euler.PacketPointJets.slowAdvection (inverse z) (J z) (K z)) :=
  ((A.multiply G.field).spatialTransport H.field).congr (fun t x θ ↦ by
    change (K (t, (x, θ))).2 (spatialInjection (inverse (t, (x, θ)) (J (t, (x, θ))).1)) =
      fderiv ℝ (fun y ↦ (K (t, y)).1) (x, θ) (inverse (t, (x, θ)) (J (t, (x, θ))).1, 0)
    exact H.spatial_eq t x θ (inverse (t, (x, θ)) (J (t, (x, θ))).1, 0))

/-- The fast advection of two spatial jet fields. -/
@[expose] def fastAdvection {normal : VectorField} (N : Coefficient T normal)
    (G : SpatialJetField P T J) (H : SpatialJetField P T K) :
    Field P T (fun z ↦ Euler.PacketPointJets.fastAdvection (normal z) (J z) (K z)) :=
  (G.field.angularTransport H.field N.path N.orbit normal N.raw_eq).congr (fun t x θ ↦ by
    change inner ℝ (normal (t, (x, θ))) (J (t, (x, θ))).1 • (K (t, (x, θ))).2 angleDirection =
      inner ℝ (normal (t, (x, θ))) (J (t, (x, θ))).1 •
        fderiv ℝ (fun y ↦ (K (t, y)).1) (x, θ) (0, 1)
    exact congrArg (inner ℝ (normal (t, (x, θ))) (J (t, (x, θ))).1 • ·)
      (H.spatial_eq t x θ (0, 1)))

end SpatialJetField

/-- The spatial pressure gradient encoded by the pressure jet. -/
@[expose] def pressureGradient (p : ScalarField) : VectorField := fun z ↦
  (toDual ℝ ℝ^3).symm ((pressureJet p z).2.comp spatialInjection)

namespace Field

variable {P T : ℝ} [Fact (0 < P)]

/-- The pressure gradient pulled back by the inverse frame. -/
@[expose] def slowPressure {inverse : Domain → ℝ^3 →L[ℝ] ℝ^3}
    (A : Coefficient T inverse) (p : ScalarField) (G : Field P T (pressureGradient p)) :
    Field P T (fun z ↦ Euler.PacketPointJets.slowPressure (inverse z) (pressureJet p z)) :=
  (A.adjoint.multiply G).congr (fun _ _ _ ↦ rfl)

/-- The linear part `A_t + M A` from a time derivative witness. -/
@[expose] def linearPart {strain : Domain → ℝ^3 →L[ℝ] ℝ^3}
    (A : Coefficient T strain) {raw raw_t : VectorField}
    (G : Field P T raw) (H : Field P T raw_t) (hT : 0 < T)
    (hd : TimeDerivative hT.le G H) (s : Set ℝ) (hs : s = Icc (0 : ℝ) T) :
    Field P T (fun z ↦ Euler.PacketPointJets.linearPart (strain z) (slicedJet s raw z)) :=
  (H.add (A.multiply G)).congr (fun t x θ ↦ by
    change (slicedJet s raw (t, (x, θ))).2 timeDirection + strain (t, (x, θ)) (raw (t, (x, θ))) =
      raw_t (t, (x, θ)) + strain (t, (x, θ)) (raw (t, (x, θ)))
    rw [hs, G.slicedJet_temporal hT H hd])

end Field
end Euler.PacketCylinderField
