/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Packets.Cylinder.Parity.Basic

public import Euler.Packets.Finite.Parity
public import Euler.Analysis.Cylinder.Reflection.Field

/-!
# Reflection oddness of cylinder paths

The packet fields of §3 are odd under the reflection `(x, θ) ↦ (-x, -θ)`. A cylinder path is
`ReflectionOdd` when its Sobolev realization changes sign under the reflection, which is
equivalent to oddness of the raw field. The property is preserved by scalar multiplication, by
identifying the time interval, and by multiplication with an even matrix coefficient.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 9 to 13.
-/

public section

noncomputable section

namespace Euler.PacketCylinderField.Field

open Set Euler.PacketProfileRecursion Euler.CylinderFieldReflection Euler.PacketPointJets

variable {P T : ℝ} [Fact (0 < P)] {raw : VectorField}

/-- The path of `G` changes sign under the cylinder reflection at every time. -/
abbrev ReflectionOdd (G : Field P T raw) : Prop :=
  ∀ t : Icc (0 : ℝ) T, reflection P (G.path t) = -G.path t

/-- An odd raw field gives a reflection-odd path. -/
theorem reflectionOdd_of_raw (G : Field P T raw) (h : JointOdd T raw) : G.ReflectionOdd :=
  fun t ↦ G.reflection_neg_of_raw_odd t (h t)

/-- Reflection oddness is preserved by scalar multiplication. -/
theorem ReflectionOdd.smul {G : Field P T raw} (h : G.ReflectionOdd) (c : ℝ) :
    (G.smul c).ReflectionOdd := by
  intro t
  change reflection P (c • G.path t) = -(c • G.path t)
  rw [map_smul, h t, smul_neg]

/-- Reflection oddness is preserved by identifying the time interval. -/
theorem ReflectionOdd.changeTime {G : Field P T raw} (h : G.ReflectionOdd)
    {T' : ℝ} (he : T = T') : (G.changeTime he).ReflectionOdd := by
  subst T'
  exact h

/-- Multiplying a reflection-odd path by an even matrix coefficient keeps it reflection odd. -/
theorem ReflectionOdd.multiply {G : Field P T raw} (h : G.ReflectionOdd)
    {a : Domain → ℝ^3 →L[ℝ] ℝ^3} (A : Coefficient T a)
    (ha : ∀ (t : Icc (0 : ℝ) T) x θ, a (t, (-x, -θ)) = a (t, (x, θ))) :
    (A.multiply G).ReflectionOdd :=
  (A.multiply G).reflectionOdd_of_raw
    ((show JointOdd T raw from fun t ↦ G.raw_odd_of_reflection_neg t (h t)).matrix_apply a ha)

end Euler.PacketCylinderField.Field
