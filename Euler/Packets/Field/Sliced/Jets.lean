/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Mathlib.Analysis.Calculus.Deriv.Mul


public import Euler.Packets.Field.Bounds.PointJets
public import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Jets on a closed time interval

The packet fields live on `[0, T]`, so their time derivatives are taken within the interval while
space and angle derivatives are ordinary Fréchet derivatives. The sliced jet joins the two into
one first jet on `Domain`, and no smooth extension across a time endpoint is assumed. Finite
packet sums commute with sliced jets.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.5.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.3, 1.4 and 9.
-/

public section

noncomputable section

namespace Euler.PacketPointJets

open Euler.FiniteGrades Finset Set

/-- The space-angle part `(x, θ)` of `Domain`. -/
abbrev SpatialDomain := ℝ^3 × ℝ

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The linear map on `Domain` with time part `v` and space-angle part `D`. -/
@[expose] def joinDerivative (v : E) (D : SpatialDomain →L[ℝ] E) : Domain →L[ℝ] E :=
  (ContinuousLinearMap.fst ℝ ℝ SpatialDomain).smulRight v+
    D.comp (ContinuousLinearMap.snd ℝ ℝ SpatialDomain)

/-- Evaluation of a joined derivative. -/
theorem joinDerivative_apply (v : E) (D : SpatialDomain →L[ℝ] E) (h : Domain) :
    joinDerivative v D h=h.1 • v+D h.2 := by rfl

/-- The jet of `f` at `z` with the time derivative taken within `s`. -/
@[expose] def slicedJet (s : Set ℝ) (f : Domain → E) (z : Domain) : Jet E :=
  (f z, joinDerivative (derivWithin (fun t ↦ f (t, z.2)) s z.1)
    (fderiv ℝ (fun y ↦ f (z.1, y)) z.2))

/-- The sliced jet of the zero field is zero. -/
theorem slicedJet_zero (s : Set ℝ) (z : Domain) : slicedJet s (0 : Domain → E) z=0 := by
  simp [slicedJet, joinDerivative]

/-- The time entry of a sliced jet. -/
theorem slicedJet_time (s : Set ℝ) (f : Domain → E) (z : Domain) :
    (slicedJet s f z).2 timeDirection=derivWithin (fun t ↦ f (t, z.2)) s z.1 := by
  change (1 : ℝ) • derivWithin (fun t ↦ f (t, z.2)) s z.1+
    (fderiv ℝ (fun y ↦ f (z.1, y)) z.2) (0 : SpatialDomain)=_
  simp

/-- The spatial entry of a sliced jet. -/
theorem slicedJet_space (s : Set ℝ) (f : Domain → E) (z : Domain) (v : ℝ^3) :
    (slicedJet s f z).2 (spatialInjection v)=fderiv ℝ (fun y ↦ f (z.1, y)) z.2 (v, 0) := by
  simp [slicedJet, joinDerivative, spatialInjection]

/-- The angle entry of a sliced jet. -/
theorem slicedJet_angle (s : Set ℝ) (f : Domain → E) (z : Domain) :
    (slicedJet s f z).2 angleDirection=fderiv ℝ (fun y ↦ f (z.1, y)) z.2 (0, 1) := by
  simp [slicedJet, joinDerivative, angleDirection]

/-- The time entry is the derivative furnished by the interval evolution. -/
theorem slicedJet_time_eq (s : Set ℝ) (f : Domain → E) (z : Domain) (v : E)
    (hs : UniqueDiffWithinAt ℝ s z.1) (ht : HasDerivWithinAt (fun t ↦ f (t, z.2)) v s z.1) :
    (slicedJet s f z).2 timeDirection=v := by
  rw [slicedJet_time, ht.derivWithin hs]

/-- The sliced jet of a finite packet sum is the packet sum of the sliced jets. -/
theorem slicedJet_fieldSum (s : Set ℝ) (M : ℕ) (κ : ℝ) (u : ℕ → Domain → E) (z : Domain)
    (ht : ∀ n ≤ M, DifferentiableWithinAt ℝ (fun t ↦ u n (t, z.2)) s z.1)
    (hx : ∀ n ≤ M, DifferentiableAt ℝ (fun y ↦ u n (z.1, y)) z.2) :
    slicedJet s (fieldSum M κ u) z=evaluate M κ (fun n ↦ slicedJet s (u n) z) := by
  have htime := HasDerivWithinAt.fun_sum (u := range (M+1))
    (fun n hn ↦ ((ht n (by have h := mem_range.mp hn; omega)).hasDerivWithinAt).const_smul (κ^n))
  have hspace := HasFDerivAt.fun_sum (u := range (M+1))
    (fun n hn ↦ ((hx n (by have h := mem_range.mp hn; omega)).hasFDerivAt).const_smul (κ^n))
  have hdt : derivWithin (fun t ↦ fieldSum M κ u (t, z.2)) s z.1=
      ∑ n ∈ range (M+1), κ^n • derivWithin (fun t ↦ u n (t, z.2)) s z.1 := by
    -- Without unique differentiability every derivative within `s` is `0`.
    by_cases hs : UniqueDiffWithinAt ℝ s z.1
    · exact htime.derivWithin hs
    · simp only [derivWithin_zero_of_not_uniqueDiffWithinAt hs, smul_zero, sum_const_zero]
  have hdx : fderiv ℝ (fun y ↦ fieldSum M κ u (z.1, y)) z.2=
      ∑ n ∈ range (M+1), κ^n • fderiv ℝ (fun y ↦ u n (z.1, y)) z.2 := hspace.fderiv
  apply Prod.ext
  · change (∑ n ∈ range (M+1), κ^n • u n z)=
      (AddMonoidHom.fst E (Domain →L[ℝ] E)) (∑ n ∈ range (M+1), κ^n • slicedJet s (u n) z)
    rw [map_sum]
    rfl
  · change joinDerivative _ _=
      (AddMonoidHom.snd E (Domain →L[ℝ] E)) (∑ n ∈ range (M+1), κ^n • slicedJet s (u n) z)
    rw [hdt, hdx, map_sum]
    change joinDerivative
      (∑ n ∈ range (M+1), κ^n • derivWithin (fun t ↦ u n (t, z.2)) s z.1)
      (∑ n ∈ range (M+1), κ^n • fderiv ℝ (fun y ↦ u n (z.1, y)) z.2)=
      ∑ n ∈ range (M+1), κ^n • joinDerivative
        (derivWithin (fun t ↦ u n (t, z.2)) s z.1) (fderiv ℝ (fun y ↦ u n (z.1, y)) z.2)
    apply ContinuousLinearMap.ext
    intro h
    simp only [joinDerivative_apply, Finset.smul_sum, _root_.sum_apply,
      smul_apply, smul_smul, sum_add_distrib, smul_add]
    congr 1
    apply sum_congr rfl
    intro n _
    rw [mul_comm]

end Euler.PacketPointJets
