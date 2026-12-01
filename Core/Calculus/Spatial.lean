/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import PDE.Analysis.Calculus.SpaceTime.TimeFirst
public import PDE.FDeriv.PartialDeriv

/-!
# Joint regularity of spatial partial derivatives

For a field `f (t, x)` on `T ×ˢ Ω` with open `Ω`, each spatial partial derivative `∂[i]` loses
one order of joint regularity, and a word of spatial partials loses its length. The partial
derivatives are LeanPDE's, and so is the fact that a Euclidean component commutes with
differentiation, `PDE.Analysis.fderiv_coordinate`.

## Main results

* `ContDiffOn.partialDeriv_snd`, `ContDiffOn.iteratedPartialDeriv_snd`: joint regularity of
  spatial partials and spatial derivative words.
-/

public section

noncomputable section

section TimeFirst

open PDE

variable {n : ℕ} {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {T : Set P} {Ω : Set (ℝ^n)} {f : P × ℝ^n → E} {r k : WithTop ℕ∞}

/-- A spatial coordinate derivative loses one order of joint regularity, on any time set. -/
theorem ContDiffOn.partialDeriv_snd (hf : ContDiffOn ℝ r f (T ×ˢ Ω))
    (i : Fin n) (hΩ : IsOpen Ω) (hkr : k + 1 ≤ r) :
    ContDiffOn ℝ k (fun p : P × ℝ^n ↦ (∂[i] (fun x ↦ f (p.1, x))) p.2) (T ×ˢ Ω) :=
  (hf.fderiv_snd hΩ hkr).clm_apply contDiffOn_const

/-- A spatial derivative word loses its length in joint regularity. -/
theorem ContDiffOn.iteratedPartialDeriv_snd (hf : ContDiffOn ℝ r f (T ×ˢ Ω))
    (word : List (Fin n)) (hΩ : IsOpen Ω) (hkr : k + word.length ≤ r) :
    ContDiffOn ℝ k
      (fun p : P × ℝ^n ↦ iteratedPartialDeriv word (fun x ↦ f (p.1, x)) p.2) (T ×ˢ Ω) := by
  induction word generalizing k with
  | nil => exact hf.of_le (by simpa using hkr)
  | cons i word ih =>
    have horder : k + 1 + word.length ≤ r := by
      rw [add_right_comm]
      simpa only [List.length_cons, Nat.cast_add, Nat.cast_one, add_assoc] using hkr
    exact (ih horder).partialDeriv_snd i hΩ le_rfl

end TimeFirst
