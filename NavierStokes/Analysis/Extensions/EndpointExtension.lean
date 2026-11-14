/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# Smooth gluing from matching one-sided derivative jets

If a curve with one real parameter is smooth on each closed half-line and all of its one-sided
derivatives agree at the common endpoint, its piecewise glue is smooth. The derivatives are
`iteratedDerivWithin` values, so each branch needs regularity only on its own closed half-line.

This is the one-variable form of the gluing step in Lemma 10.3 of the paper, where the force from
`t < 1` is joined to a Taylor-Borel series whose coefficients are the limits of Lemma 10.2.

## Main definitions

* `glue`: the piecewise glue at `a`.
* `gluedJet`: the glue of the one-sided derivative jets.

## Main results

* `iteratedDeriv_glue`: the derivatives of the glue are the glued jets.
* `contDiff_glue`: the glue is smooth.
-/

public section

noncomputable section

open Set
open scoped ContDiff

namespace NavierStokes.EndpointExtension

/-- Take the left branch through the joining point, and the right branch after it. -/
@[expose] def glue {V : Type*} (a : ℝ) (left right : ℝ → V) (x : ℝ) : V :=
  if x ≤ a then left x else right x

/-- The glued function agrees with the left branch through the joining point. -/
theorem glue_eq_left {V : Type*} {a x : ℝ} {left right : ℝ → V} (hx : x ≤ a) :
    glue a left right x = left x := by
  simp only [glue, ite_eq_left hx]

/-- Matching endpoint values let the glued function agree with the right
branch on its entire closed half-line, including the joining point. -/
theorem glue_eqOn_right {V : Type*} {a : ℝ} {left right : ℝ → V}
    (hvalue : left a = right a) : EqOn (glue a left right) right (Ici a) := by
  intro x hx
  by_cases hxa : x ≤ a
  · obtain rfl := le_antisymm hxa hx
    simpa only [glue, ite_eq_left le_rfl] using hvalue
  · simp only [glue, ite_eq_right hxa]

section Normed

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- First-order gluing: compatible one-sided derivatives combine into an
ordinary derivative at the join, as well as away from it. -/
private theorem hasDerivAt_glue {a : ℝ} {left right leftDeriv rightDeriv : ℝ → V}
    (hleft : ∀ x ≤ a, HasDerivWithinAt left (leftDeriv x) (Iic a) x)
    (hright : ∀ x, a ≤ x → HasDerivWithinAt right (rightDeriv x) (Ici a) x)
    (hvalue : left a = right a) (hderiv : leftDeriv a = rightDeriv a) (x : ℝ) :
    HasDerivAt (glue a left right) (glue a leftDeriv rightDeriv x) x := by
  have hL (y : ℝ) (hy : y ≤ a) :
      HasDerivWithinAt (glue a left right) (leftDeriv y) (Iic a) y :=
    (hleft y hy).congr_of_mem (fun z hz ↦ glue_eq_left hz) hy
  have hR (y : ℝ) (hy : a ≤ y) :
      HasDerivWithinAt (glue a left right) (rightDeriv y) (Ici a) y :=
    (hright y hy).congr_of_mem (glue_eqOn_right hvalue) hy
  rcases lt_trichotomy x a with hlt | heq | hgt
  · simpa only [glue, ite_eq_left hlt.le] using (hL x hlt.le).hasDerivAt (Iic_mem_nhds hlt)
  · subst x
    have h := (hL a le_rfl).union (hderiv ▸ hR a le_rfl)
    simpa only [Iic_union_Ici, hasDerivWithinAt_univ, glue, ite_eq_left le_rfl] using h
  · simpa only [glue, ite_eq_right (not_le_of_gt hgt)] using
      (hR x hgt.le).hasDerivAt (Ici_mem_nhds hgt)

/-- Glue the `n`-th derivatives on the two closed half-lines. -/
@[expose] def gluedJet (a : ℝ) (left right : ℝ → V) (n : ℕ) : ℝ → V :=
  glue a (iteratedDerivWithin n left (Iic a)) (iteratedDerivWithin n right (Ici a))

variable {a : ℝ} {left right : ℝ → V}
  (hleft : ContDiffOn ℝ ∞ left (Iic a))
  (hright : ContDiffOn ℝ ∞ right (Ici a))
  (hmatch : ∀ n : ℕ,
    iteratedDerivWithin n left (Iic a) a = iteratedDerivWithin n right (Ici a) a)
include hleft hright hmatch

/-- Smoothness on each side supplies the next derivative; matching endpoint
jets makes every glued jet ordinarily differentiable across the endpoint. -/
private theorem hasDerivAt_gluedJet (n : ℕ) (x : ℝ) :
    HasDerivAt (gluedJet a left right n) (gluedJet a left right (n + 1) x) x := by
  have hn := ENat.natCast_lt_of_coe_top_le_withTop le_rfl n
  refine hasDerivAt_glue (fun y hy ↦ ?_) (fun y hy ↦ ?_) (hmatch n) (hmatch (n + 1)) x
  · simpa only [iteratedDerivWithin_succ] using
      (hleft.differentiableOn_iteratedDerivWithin hn (uniqueDiffOn_Iic a) y hy).hasDerivWithinAt
  · simpa only [iteratedDerivWithin_succ] using
      (hright.differentiableOn_iteratedDerivWithin hn (uniqueDiffOn_Ici a) y hy).hasDerivWithinAt

/-- Every ordinary derivative of the glued function is exactly the appropriate
piecewise one-sided derivative, including at the joining point. -/
theorem iteratedDeriv_glue (n : ℕ) :
    iteratedDeriv n (glue a left right) = gluedJet a left right n := by
  induction n with
  | zero => simp only [iteratedDeriv_zero, gluedJet, iteratedDerivWithin_zero]
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    funext x
    exact (hasDerivAt_gluedJet hleft hright hmatch n x).deriv

/-- Main smooth gluing theorem. The inputs require smoothness only on each
closed half-line and matching one-sided jets. -/
theorem contDiff_glue : ContDiff ℝ ∞ (glue a left right) := by
  apply contDiff_of_differentiable_iteratedDeriv
  intro n _
  rw [iteratedDeriv_glue hleft hright hmatch n]
  exact fun x ↦ (hasDerivAt_gluedJet hleft hright hmatch n x).differentiableAt

end Normed

end NavierStokes.EndpointExtension
