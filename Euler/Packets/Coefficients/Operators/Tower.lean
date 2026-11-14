/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Coefficients.Basic
public import Euler.Packets.Coefficients.Path.Sobolev

/-!
# Coefficient towers from packet coefficients

The all-order correction construction takes its coefficients as towers: a
smooth coefficient together with bounded multiplication operators on every
Sobolev space. A packet matrix coefficient gives such a tower through the
shared `Euler.CoefficientPath` API, and on each Sobolev space the tower acts
by multiplication by the coefficient path.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Sections 3.1 and 3.2.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.1, 1.2 and 13.1.
-/

public section

noncomputable section

namespace Euler.PacketCylinderField.Coefficient

open Set Euler.LiftedGradientSpace Euler.CylinderSobolevSpace Euler.SobolevCoefficientPressure
  Euler.CoefficientPath Euler.LpCylinderRectangular Euler.PacketPointJets

variable (P : ℝ) [Fact (0 < P)] {T : ℝ} {raw : Domain → ℝ^3 →L[ℝ] ℝ^3}

/-- The coefficient tower of a packet matrix coefficient: the smooth
coefficient and its Sobolev jets at every order. -/
@[expose] def toCoefficientTower (A : Coefficient T raw) :
    Euler.AllOrderCorrectionData.CoefficientTower P T where
  coefficient := smoothCoefficient P A.path A.orbit
  jet q t := coefficientJet P A.path A.orbit q t
  continuous q := sobolevOperator_continuous P A.path A.orbit q

/-- The tower coefficient at `(x, θ)` is the coefficient path at `x`. -/
@[simp] theorem toCoefficientTower_coefficient (A : Coefficient T raw)
    (t : Icc (0 : ℝ) T) (x : LiftDomain P) :
    ((A.toCoefficientTower P).coefficient t).coefficient x = A.path t x.1 := by rfl

/-- The tower operator is the full multiplication operator of the
coefficient path. -/
private theorem toCoefficientTower_operator (A : Coefficient T raw)
    (t : Icc (0 : ℝ) T) :
    ((A.toCoefficientTower P).coefficient t).operator = fullOperatorMap P (A.path t) :=
  smoothCoefficient_operator P A.path A.orbit t

/-- The tower operator is continuous in time. -/
theorem toCoefficientTower_operator_continuous (A : Coefficient T raw) :
    Continuous (fun t ↦ ((A.toCoefficientTower P).coefficient t).operator) :=
  smoothCoefficient_operator_continuous P A.path A.orbit

/-- On each Sobolev space the tower jet acts by multiplication by the
coefficient path. -/
theorem toCoefficientTower_sobolev_value (A : Coefficient T raw)
    (q : ℕ) (t : Icc (0 : ℝ) T) (u : SobolevSpace P q) :
    value P (coefficientSobolevOperator P ((A.toCoefficientTower P).jet q t) u) =
      fullOperatorMap P (A.path t) (value P u) := by
  rw [coefficientSobolevOperator_value]
  exact congrArg (fun L ↦ L (value P u)) (toCoefficientTower_operator P A t)

end Euler.PacketCylinderField.Coefficient
