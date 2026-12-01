/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Coefficients.Basic
public import Euler.Packets.Coefficients.Path.Orbit

/-!
# Algebra and spatial derivatives of packet coefficients

A packet coefficient is a raw field together with a continuous path of
bounded functions whose spatial translation orbit is smooth. Sums, scalar
multiples and spatial derivatives of coefficients are again coefficients,
for values in any real normed space. Composition is defined for
operator-valued coefficients.

## Main definitions

* `Coefficient.comp`, `Coefficient.add`, `Coefficient.smul`: composition, sum and scalar multiple of
  coefficients.
* `Coefficient.spatialDerivative`: the spatial derivative of a coefficient in a direction.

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

open Set ContinuousLinearMap Euler.MeanCoefficients Euler.BoundedFieldCalculus Euler.PacketPointJets
open scoped ContDiff BoundedContinuousFunction


variable {T : ℝ} {a b : Domain → ℝ^3 →L[ℝ] ℝ^3}

/-- The pointwise composition of two operator-valued coefficients. -/
@[expose] def comp (A : Coefficient T a) (B : Coefficient T b) :
    Coefficient T (fun z ↦ (a z).comp (b z)) where
  path := pathCompositionMap A.path B.path
  orbit := by
    have he : translateCoefficientPath (pathCompositionMap A.path B.path) =
        fun v ↦ pathCompositionMap (translateCoefficientPath A.path v)
            (translateCoefficientPath B.path v) := by rfl
    rw [he]
    exact pathComposition_contDiff _ _ A.orbit B.orbit
  raw_eq t x θ := by rw [A.raw_eq, B.raw_eq]; rfl

/-- The path of a composition is the pointwise composition of the paths. -/
@[simp] theorem comp_path_apply (A : Coefficient T a) (B : Coefficient T b)
    (t : Icc (0 : ℝ) T) (x : ℝ^3) : (A.comp B).path t x = (A.path t x).comp (B.path t x) := by rfl

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {a b : Domain → E}

/-- The sum of two coefficients on the same time interval. -/
@[expose] def add (A : Coefficient T a) (B : Coefficient T b) :
    Coefficient T (a+b) where
  path := A.path+B.path
  orbit := by
    convert A.orbit.add B.orbit using 1
    funext v
    apply ContinuousMap.ext
    intro t
    apply BoundedContinuousFunction.ext
    intro x
    rfl
  raw_eq t x θ := by change a (t, (x, θ))+b (t, (x, θ)) = _; rw [A.raw_eq, B.raw_eq]; rfl

/-- A scalar multiple of a coefficient. -/
@[expose] def smul (A : Coefficient T a) (c : ℝ) : Coefficient T (c • a) where
  path := c • A.path
  orbit := by
    convert A.orbit.const_smul c using 1
    funext v
    apply ContinuousMap.ext
    intro t
    apply BoundedContinuousFunction.ext
    intro x
    rfl
  raw_eq t x θ := by change c • a (t, (x, θ)) = _; rw [A.raw_eq]; rfl

/-- The spatial derivative of a coefficient in the direction `v`, obtained by
differentiating the translation orbit, uniformly in time. -/
@[expose] def spatialDerivative (A : Coefficient T a) (v : ℝ^3) :
    Coefficient T (fun z ↦ fderiv ℝ (fun x ↦ a (z.1, (x, z.2.2))) z.2.1 v) where
  path := orbitDerivativePath A.path v
  orbit := orbitDerivativePath_orbit A.path A.orbit v
  raw_eq t x θ := by
    have he : (fun y : ℝ^3 ↦ a (t, (y, θ))) = (A.path t : ℝ^3 → E) :=
      funext (fun y ↦ A.raw_eq t y θ)
    change fderiv ℝ (fun y : ℝ^3 ↦ a (t, (y, θ))) x v = orbitDerivativePath A.path v t x
    rw [he, orbitDerivativePath_apply A.path A.orbit]

/-- The path of a scalar multiple is the scalar multiple of the path. -/
@[simp] theorem smul_path_apply (A : Coefficient T a) (c : ℝ)
    (t : Icc (0 : ℝ) T) (x : ℝ^3) : (A.smul c).path t x = c • A.path t x := by rfl

/-- The path of the spatial derivative is the spatial derivative of the
path. -/
theorem spatialDerivative_path_apply (A : Coefficient T a) (v : ℝ^3)
    (t : Icc (0 : ℝ) T) (x : ℝ^3) :
    (A.spatialDerivative v).path t x = fderiv ℝ (A.path t : ℝ^3 → E) x v :=
  orbitDerivativePath_apply A.path A.orbit v t x

end General

end Euler.PacketCylinderField.Coefficient
