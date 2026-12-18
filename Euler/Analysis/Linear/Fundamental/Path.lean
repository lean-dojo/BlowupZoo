/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Linear.Duhamel.Basic
public import PDE.Analysis.Evolution.ODE.Linear.Fundamental.Interval

/-!
# Continuous fundamental paths on a compact interval

A continuous coefficient `B` on `[0, T]` in a real Banach algebra has forward and inverse
fundamental paths with no smallness hypothesis. They are LeanPDE's `fundamentalSolutionIcc` for the
clamped coefficient, read on `[0, T]`. They satisfy the forward initial value, the two-sided inverse
identities and the within-interval derivative formulas, and every continuous bounded operator
coefficient has an `Evolution`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.LinearFundamentalExistence

open Set ContinuousLinearMap Euler.VolterraConvolution Euler.LinearDuhamel
open PDE.Analysis.Evolution (fundamentalSolutionIcc)

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  (T : ℝ) (hT : 0 ≤ T) (B : C(Icc (0 : ℝ) T, A))

/-- The continuous paths constructed from the Banach-space ODE. -/
structure FundamentalPath where
  /-- The fundamental solution `t ↦ Φ(t)` of `Φ' = B Φ`, `Φ(0) = 1`. -/
  forward : C(Icc (0 : ℝ) T, A)
  /-- The pointwise inverse `t ↦ Φ(t)⁻¹`. -/
  backward : C(Icc (0 : ℝ) T, A)
  /-- `Φ(0) = 1`. -/
  forward_initial : forward ⟨0, le_rfl, hT⟩ = 1
  /-- `Φ(t) Φ(t)⁻¹ = 1`. -/
  forward_backward : ∀ t, forward t * backward t = 1
  /-- `Φ(t)⁻¹ Φ(t) = 1`. -/
  backward_forward : ∀ t, backward t * forward t = 1
  /-- `Φ` solves `Φ' = B Φ` within `[0,T]`. -/
  derivative : ∀ t : Icc (0 : ℝ) T,
    HasDerivWithinAt (extendPath T hT forward) (B t * forward t) (Icc (0 : ℝ) T) t

/-- The fundamental paths of a continuous coefficient, with no smallness hypothesis. -/
@[expose] def fundamentalPath : FundamentalPath T hT B :=
  let S := fundamentalSolutionIcc (extendPath_continuous T hT B).continuousOn ⟨0, le_rfl, hT⟩
  { forward := ⟨_, S.continuousOn_forward.domRestrict⟩
    backward := ⟨_, S.continuousOn_backward.domRestrict⟩
    forward_initial := S.forward_initial
    forward_backward := fun t ↦ S.forward_mul_backward t t.property
    backward_forward := fun t ↦ S.backward_mul_forward t t.property
    derivative := fun t ↦ by
      have hd := S.forward_hasDerivWithinAt t t.property
      simp only [extendPath, projIcc_of_mem hT t.property] at hd
      exact hd.congr_of_mem (fun s hs ↦ by simp only [extendPath, projIcc_of_mem hT hs]; rfl)
        t.property }

end Euler.LinearFundamentalExistence

namespace Euler.LinearDuhamel

open Set Euler.LinearFundamentalExistence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  (T : ℝ) (hT : 0 ≤ T) (B : C(Icc (0 : ℝ) T, E →L[ℝ] E))

/-- A homogeneous evolution constructed for an arbitrary continuous operator coefficient. -/
@[expose] def constructedEvolution : Evolution T hT B where
  forward := (fundamentalPath T hT B).forward
  backward := (fundamentalPath T hT B).backward
  forward_backward := (fundamentalPath T hT B).forward_backward
  backward_forward := (fundamentalPath T hT B).backward_forward
  derivative := (fundamentalPath T hT B).derivative

/-- Its forward path starts at the identity. -/
theorem constructedEvolution_initial :
    (constructedEvolution T hT B).forward ⟨0, le_rfl, hT⟩ = ContinuousLinearMap.id ℝ E :=
  (fundamentalPath T hT B).forward_initial

include hT in
/-- Two solutions of a continuous linear homogeneous equation with equal initial values agree. -/
theorem homogeneous_unique (f g : ℝ → E)
    (hf : ∀ t : Icc (0 : ℝ) T, HasDerivWithinAt f (B t (f t)) (Icc (0 : ℝ) T) t)
    (hg : ∀ t : Icc (0 : ℝ) T, HasDerivWithinAt g (B t (g t)) (Icc (0 : ℝ) T) t)
    (h0 : f 0 = g 0) (t : Icc (0 : ℝ) T) : f t = g t := by
  have he (a : ℝ → E) (ha : ∀ t : Icc (0 : ℝ) T,
      HasDerivWithinAt a (B t (a t)) (Icc (0 : ℝ) T) t) :
      a t = (constructedEvolution T hT B).solution 0 (a 0) t :=
    (constructedEvolution T hT B).solution_unique 0 (a 0) a
      (fun s ↦ by simpa only [zero_apply, add_zero] using ha s) rfl t
  rw [he f hf, he g hg, h0]

end Euler.LinearDuhamel
