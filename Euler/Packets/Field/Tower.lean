/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Cylinder.Field.Algebra.Products
public import Euler.Correction.AllOrder.Correction.Data

/-!
# Sobolev towers of packet cylinder fields

A packet field is a smooth path of cylinder fields whose translation orbit is smooth. Such a path
has a continuous realization in every Sobolev space `H^q` of the lifted cylinder, and these
realizations agree pointwise with the path. The resulting `FieldTower` is the input format of the
all-order correction energy. Time derivatives of the field become one-sided time derivatives of
every realization.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.5.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.3, 1.4 and 9.
-/

public section

noncomputable section

namespace Euler.PacketCylinderField.Field

open Set MeasureTheory Euler.LiftedGradientSpace Euler.CylinderSobolevSpace
  Euler.CylinderSmoothOrbit Euler.PacketProfileRecursion Euler.VolterraConvolution

variable {P T : ℝ} [Fact (0 < P)] {raw raw_t : VectorField}

/-- The Sobolev tower of a packet field: its path, with the order `q` realization built from the
mixed translation orbit of `G`. -/
@[expose] def toFieldTower (G : Field P T raw) : Euler.AllOrderCorrectionData.FieldTower P T where
  field := G.path
  realization q := sobolevPath P q G.path G.orbit
  value_eq q t := sobolevPath_value P q G.path G.orbit t

/-- The field of the tower is the path of `G`. -/
@[simp] theorem toFieldTower_field (G : Field P T raw) : G.toFieldTower.field = G.path := by rfl

/-- The order `q` realization of the tower is the Sobolev path of `G`. -/
@[simp] theorem toFieldTower_realization (G : Field P T raw) (q : ℕ) :
    G.toFieldTower.realization q = sobolevPath P q G.path G.orbit := by rfl

/-- Every realization evaluates to the path of `G`. -/
theorem toFieldTower_value (G : Field P T raw) (q : ℕ) (t : Icc (0 : ℝ) T) :
    value P (G.toFieldTower.realization q t) = G.path t := G.toFieldTower.value_eq q t

/-- The common value of the realizations agrees almost everywhere with the pointwise
representative of the packet field. -/
theorem toFieldTower_value_ae (G : Field P T raw) (q : ℕ) (t : Icc (0 : ℝ) T) :
    (value P (G.toFieldTower.realization q t) : LiftDomain P → ℝ^3) =ᵐ[liftMeasure P]
      pointField P G.path G.orbit t := by
  rw [G.toFieldTower_value]
  exact pointField_ae P G.path G.orbit t

/-- Time derivatives lift simultaneously to all finite Sobolev
orders, including the one-sided derivatives at the interval endpoints. -/
theorem toFieldTower_hasDerivWithinAt (G : Field P T raw) (H : Field P T raw_t)
    (hT : 0 ≤ T) (hd : TimeDerivative hT G H) (q : ℕ) (t : Icc (0 : ℝ) T) :
    HasDerivWithinAt (extendPath T hT (G.toFieldTower.realization q))
      (H.toFieldTower.realization q t) (Icc (0 : ℝ) T) t :=
  sobolevPath_hasDerivWithinAt P T hT G.path H.path G.orbit H.orbit hd q t

end Euler.PacketCylinderField.Field
