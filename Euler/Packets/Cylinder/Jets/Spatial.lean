/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Cylinder.Field.Algebra.Basic

/-!
# Spatial jet fields

The nonlinear terms of (3.35) use the value and the `(x, θ)` derivatives of each jet. A spatial
jet field is a field witness for the value whose jet derivative is the derivative of the value;
the time component is left free. Spatial jet fields are closed under zero, congruence and sums.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.5.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.3, 1.4 and 9.
-/

public section

noncomputable section

namespace Euler.PacketCylinderField

open Set ContinuousLinearMap Euler.PacketPointJets Euler.PacketProfileRecursion
open scoped ContDiff

/-- A field witness for the value of a jet whose spatial part is the derivative of the value. -/
structure SpatialJetField (P T : ℝ) [Fact (0 < P)] (J : Domain → VectorJet) where
  /-- A field witness for the value of the jet. -/
  field : Field P T (fun z ↦ (J z).1)
  /-- The spatial part of the jet is the derivative of the value. -/
  spatial_eq : ∀ (t : Icc (0 : ℝ) T) x θ (v : SpatialDomain),
    (J (t, (x, θ))).2 (0, v) = fderiv ℝ (fun y ↦ (J (t, y)).1) (x, θ) v

namespace SpatialJetField

variable {P T : ℝ} [Fact (0 < P)] {J K J' : Domain → VectorJet}

/-- The sliced jet of a field witness. -/
@[expose] def ofField {raw : VectorField} (s : Set ℝ) (G : Field P T raw) :
    SpatialJetField P T (slicedJet s raw) where
  field := G
  spatial_eq t x θ v := by
    change joinDerivative _ _ (0, v) = fderiv ℝ (fun y ↦ raw (t, y)) (x, θ) v
    simp only [joinDerivative_apply, zero_smul, zero_add]

/-- The zero spatial jet field. -/
def zero (P T : ℝ) [Fact (0 < P)] : SpatialJetField P T (0 : Domain → VectorJet) where
  field := Field.zero P T
  spatial_eq t x θ v := by simp

/-- Transport along an equality of jets. -/
def congr (G : SpatialJetField P T J)
    (he : ∀ (t : Icc (0 : ℝ) T) x θ, J' (t, (x, θ)) = J (t, (x, θ))) : SpatialJetField P T J' where
  field := G.field.congr (fun t x θ ↦ congrArg Prod.fst (he t x θ))
  spatial_eq t x θ v := by
    have hv : (fun y ↦ (J' (t, y)).1) = fun y ↦ (J (t, y)).1 :=
      funext (fun y ↦ congrArg Prod.fst (he t y.1 y.2))
    rw [he, hv]
    exact G.spatial_eq t x θ v

/-- The sum of two spatial jet fields. -/
def add (G : SpatialJetField P T J) (H : SpatialJetField P T K) : SpatialJetField P T (J+K) where
  field := G.field.add H.field
  spatial_eq t x θ v := by
    change (J (t, (x, θ))).2 (0, v)+(K (t, (x, θ))).2 (0, v) =
      fderiv ℝ (fun y ↦ (J (t, y)).1+(K (t, y)).1) (x, θ) v
    rw [G.spatial_eq, H.spatial_eq, fderiv_fun_add
      ((G.field.raw_smooth t).differentiable (by simp) (x, θ))
      ((H.field.raw_smooth t).differentiable (by simp) (x, θ))]
    rfl

end SpatialJetField
end Euler.PacketCylinderField
