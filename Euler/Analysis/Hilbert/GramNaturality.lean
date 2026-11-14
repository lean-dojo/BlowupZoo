/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Transverse.Frame.Gram.Inverse

/-!
# Naturality of the Gram inverse

If bounded maps `A` and `B` intertwine two frames `Q` and `R` and their adjoints, then `A`
intertwines the Gram operators `Q* Q` and `R* R` and hence their positive inverses. This is used to
show that the Dirichlet inverses on the cylinder commute with its symmetries.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.GramNaturality

open ContinuousLinearMap InnerProductSpace Euler.TransverseGramInverse

variable {U V E F : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- The backward intertwining relation for adjoints, stated for `R*` and `Q*`. -/
private theorem adjoint_intertwines (A : U →L[ℝ] V) (B : E →L[ℝ] F)
    (Q : U →L[ℝ] E) (R : V →L[ℝ] F)
    (hback : ∀ v, Q (A.adjoint v) = B.adjoint (R v)) (f : E) :
    R.adjoint (B f) = A (Q.adjoint f) := by
  apply ext_inner_right ℝ
  intro v
  rw [adjoint_inner_left, ← adjoint_inner_right, ← hback,
    ← adjoint_inner_left, adjoint_inner_right]

/-- Intertwining maps commute with the Gram operators. -/
private theorem gram_intertwines (A : U →L[ℝ] V) (B : E →L[ℝ] F)
    (Q : U →L[ℝ] E) (R : V →L[ℝ] F)
    (hforward : ∀ u, R (A u) = B (Q u))
    (hback : ∀ v, Q (A.adjoint v) = B.adjoint (R v)) (u : U) :
    gram R (A u) = A (gram Q u) := by
  change R.adjoint (R (A u)) = _
  rw [hforward, adjoint_intertwines A B Q R hback]
  rfl

/-- Intertwining maps commute with the positive Gram inverses. -/
private theorem gramInverse_intertwines (A : U →L[ℝ] V) (B : E →L[ℝ] F)
    (Q : U →L[ℝ] E) (R : V →L[ℝ] F)
    (c : ℝ) (hc : 0 < c) (hQ : ∀ u, c * ‖u‖ ^ 2 ≤ ‖Q u‖ ^ 2)
    (d : ℝ) (hd : 0 < d) (hR : ∀ v, d * ‖v‖ ^ 2 ≤ ‖R v‖ ^ 2)
    (hforward : ∀ u, R (A u) = B (Q u))
    (hback : ∀ v, Q (A.adjoint v) = B.adjoint (R v)) (f : U) :
    gramInverse R d hd hR (A f) = A (gramInverse Q c hc hQ f) := by
  have he := gram_intertwines A B Q R hforward hback (gramInverse Q c hc hQ f)
  rw [gram_gramInverse_apply] at he
  have hi := congrArg (gramInverse R d hd hR) he
  rw [gramInverse_gram_apply] at hi
  exact hi.symm

/-- In particular the acceleration formula respects a compatible
coordinate map and physical map. -/
theorem acceleration_intertwines (A : U →L[ℝ] V) (B : E →L[ℝ] F)
    (Q Q₁ : U →L[ℝ] E) (R R₁ : V →L[ℝ] F)
    (c : ℝ) (hc : 0 < c) (hQ : ∀ u, c * ‖u‖ ^ 2 ≤ ‖Q u‖ ^ 2)
    (d : ℝ) (hd : 0 < d) (hR : ∀ v, d * ‖v‖ ^ 2 ≤ ‖R v‖ ^ 2)
    (hforward : ∀ u, R (A u) = B (Q u))
    (hforward₁ : ∀ u, R₁ (A u) = B (Q₁ u))
    (hback : ∀ v, Q (A.adjoint v) = B.adjoint (R v)) (f : E) (v : U) :
    gramInverse R d hd hR (R.adjoint (B f - (2 : ℝ) • R₁ (A v))) =
      A (gramInverse Q c hc hQ (Q.adjoint (f - (2 : ℝ) • Q₁ v))) := by
  rw [hforward₁, ← map_smul, ← map_sub, adjoint_intertwines A B Q R hback,
    gramInverse_intertwines A B Q R c hc hQ d hd hR hforward hback]

end Euler.GramNaturality
