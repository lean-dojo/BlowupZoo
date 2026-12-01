/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Cylinder.Field.Algebra.Products
public import Euler.Analysis.Bounded.Field.Calculus

/-!
# Bounded coefficient paths

A packet coefficient is a bounded spatial field, continuous in time, whose translation orbit is
smooth and whose cylinder representative does not depend on the angle. Such paths are identified
with the raw packet coefficients; they multiply packet fields and have pointwise adjoints. The
inverse frame, strain and normal are packaged as coefficient data.

## Main definitions

* `Coefficient`: a bounded coefficient path with smooth translation orbit.
* `Coefficient.multiply`: a packet field multiplied by an operator coefficient.
* `Coefficient.adjoint`: the pointwise adjoint of an operator coefficient.
* `CoefficientData`: the inverse frame, strain and normal as coefficients.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Sections 3.1 and 3.2.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.1, 1.2 and 13.1.
-/

public section

noncomputable section

namespace Euler.PacketCylinderField

open Set ContinuousLinearMap Euler.MeanCoefficients Euler.BoundedFieldCalculus Euler.PacketPointJets
  Euler.PacketProfileRecursion
open scoped ContDiff BoundedContinuousFunction

private local instance : NormedAddCommGroup (ℝ^3 →L[ℝ] ℝ^3) := inferInstance
private local instance : NormedSpace ℝ (ℝ^3 →L[ℝ] ℝ^3) := inferInstance
private local instance : NormedAddCommGroup (ℝ^3 →ᵇ ℝ^3 →L[ℝ] ℝ^3) := inferInstance
private local instance : NormedSpace ℝ (ℝ^3 →ᵇ ℝ^3 →L[ℝ] ℝ^3) := inferInstance

/-- A packet coefficient is a bounded spatial field, continuous in time, whose
translation orbit is smooth. Its raw cylinder representative is independent of
the angular coordinate. The value space can be a vector space or an operator
space, so inverse frames, strains and normals share the same regularity API. -/
structure Coefficient {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ℝ) (raw : Domain → E) where
  /-- The coefficient as a continuous path `t ↦ G(t, ·)` of bounded spatial fields on `[0, T]`. -/
  path : C(Icc (0 : ℝ) T, ℝ^3 →ᵇ E)
  /-- The spatial translation orbit of the continuous coefficient path is smooth. -/
  orbit : ContDiff ℝ ∞ (translateCoefficientPath path)
  /-- On [0,T], the raw cylinder coefficient equals the stored spatial path and is independent
  of the angular variable. -/
  raw_eq : ∀ (t : Icc (0 : ℝ) T) x θ, raw (t, (x, θ)) = path t x

namespace Coefficient

/-- Transport a coefficient along an equality of time horizons. The spatial
field and all its translation derivatives are unchanged. -/
def changeTime {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T T' : ℝ} {raw : Domain → E}
    (G : Coefficient T raw) (h : T = T') : Coefficient T' raw := h ▸ G

/-- Translation estimates do not lose radius or amplitude when equal time
horizons are identified. This applies to every coefficient value space. -/
theorem changeTime_translation_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {T T' : ℝ}
    {raw : Domain → E} (G : Coefficient T raw)
    (h : T = T') (n : ℕ) (a : ℝ^3) (C : ℝ)
    (hb : ‖iteratedFDeriv ℝ n (translateCoefficientPath G.path) a‖ ≤ C) :
    ‖iteratedFDeriv ℝ n (translateCoefficientPath (G.changeTime h).path) a‖ ≤ C := by
  subst T'
  exact hb

variable {P T : ℝ} [Fact (0 < P)] {coef : Domain → ℝ^3 →L[ℝ] ℝ^3} {raw : VectorField}

/-- Multiply a packet field by an operator coefficient pointwise. -/
@[expose] def multiply (A : Coefficient T coef) (G : Field P T raw) :
    Field P T (fun z ↦ coef z (raw z)) :=
  G.multiply A.path A.orbit coef A.raw_eq

/-- The pointwise adjoint of an operator coefficient is again a coefficient. -/
@[expose] def adjoint (A : Coefficient T coef) :
    Coefficient T (fun z ↦ (coef z).adjoint) where
  path := pathAdjointMap A.path
  orbit := by
    have he : translateCoefficientPath (pathAdjointMap A.path) =
        (pathAdjointMap (α := ℝ^3) (K := Icc (0 : ℝ) T) (U := ℝ^3) (E := ℝ^3)) ∘
          translateCoefficientPath A.path := by
      funext a
      apply ContinuousMap.ext
      intro t
      apply BoundedContinuousFunction.ext
      intro x
      rfl
    rw [he]
    exact (pathAdjointMap (α := ℝ^3) (K := Icc (0 : ℝ) T) (U := ℝ^3) (E := ℝ^3)).contDiff.comp
        A.orbit
  raw_eq t x θ := by rw [A.raw_eq]; rfl

end Coefficient

/-- The regularity of the three source coefficients of `O`: the inverse frame, the strain and the
normal are packet coefficients on `[0, T]`, and `O` has angle period `P` and time set `[0, T]`. -/
structure CoefficientData (P T : ℝ) (O : Operators) where
  /-- The operator period is the chosen cylinder period P. -/
  period_eq : O.period = P
  /-- The operator time interval is exactly the closed interval [0,T]. -/
  interval_eq : O.interval = Icc (0 : ℝ) T
  /-- The inverse frame `F⁻¹` of `O` as a packet coefficient. -/
  inverse : Coefficient T O.inverseFrame
  /-- The strain `M` of `O` as a packet coefficient. -/
  strain : Coefficient T O.strain
  /-- The phase normal `m` of `O` as a packet coefficient. -/
  normal : Coefficient T O.normal

end Euler.PacketCylinderField
