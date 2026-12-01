/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Mathlib.Analysis.Calculus.ContDiff.Operations

public import Euler.Analysis.Continuous.Path.Composition
public import Euler.Transverse.Frame.Gram.Path
import Euler.Transverse.Strong.Estimates

/-!
# The Gram inverse in the Banach algebra of operator paths

The pointwise Gram inverse of a path `Q` with a uniform lower frame bound is the ring inverse of a
unit in the Banach algebra of continuous operator paths. Smooth dependence on external parameters
therefore follows from smoothness of inversion at units, and the solve map `g ↦ (Q*Q)⁻¹ g` inherits
its equation, norm bound and smoothness. This is the operator `T(t)⁻¹` of §3.3.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.3.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 8.
-/

public section

noncomputable section

namespace Euler.ContinuousGramPath

open Set ContinuousLinearMap Euler.ContinuousTimeIntegral Euler.ContinuousPathCalculus
  Euler.ContinuousPathComposition Euler.TransverseGramInverse Euler.TransverseGramPath
  Euler.TransverseStrongEstimates Euler.Gevrey
open scoped ContDiff

variable {U E : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

variable (T : ℝ) (Q : C(Icc (0 : ℝ) T, U →L[ℝ] E))
  (c : ℝ) (hc : 0 < c) (hQ : ∀ t v, c * ‖v‖ ^ 2 ≤ ‖Q t v‖ ^ 2)

/-- The Gram path and its continuous inverse form a unit. -/
def gramPathUnit : (C(Icc (0 : ℝ) T, U →L[ℝ] U))ˣ where
  val := gramPath T Q
  inv := gramInversePath T Q c hc hQ
  val_inv := by
    apply ContinuousMap.ext
    intro t
    apply ContinuousLinearMap.ext
    intro v
    exact gram_gramInverse_apply (Q t) c hc (hQ t) v
  inv_val := by
    apply ContinuousMap.ext
    intro t
    apply ContinuousLinearMap.ext
    intro v
    exact gramInverse_gram_apply (Q t) c hc (hQ t) v

/-- The constructed path is exactly Banach-algebra inversion of the Gram coefficient. -/
private theorem gramInversePath_eq_ringInverse :
    gramInversePath T Q c hc hQ = Ring.inverse (gramPath T Q) :=
  (Ring.inverse_unit (M₀ := C(Icc (0 : ℝ) T, U →L[ℝ] U)) (gramPathUnit T Q c hc hQ)).symm

/-- The inverse acting on continuous forcing paths. -/
@[expose] def solve : C(Icc (0 : ℝ) T, U) →L[ℝ] C(Icc (0 : ℝ) T, U) :=
  multiplier (gramInversePath T Q c hc hQ)

/-- The continuous solution satisfies the coefficient equation. -/
theorem solve_equation (f : C(Icc (0 : ℝ) T, U)) :
    multiplier (gramPath T Q) (solve T Q c hc hQ f) = f := by
  apply ContinuousMap.ext
  intro t
  exact gram_gramInverse_apply (Q t) c hc (hQ t) (f t)

/-- The constructed inverse is also a left inverse in the uniform path space. -/
theorem solve_left_inverse (f : C(Icc (0 : ℝ) T, U)) :
    solve T Q c hc hQ (multiplier (gramPath T Q) f) = f := by
  apply ContinuousMap.ext
  intro t
  exact gramInverse_gram_apply (Q t) c hc (hQ t) (f t)

/-- The uniform-in-time inverse has the same coercive bound. -/
theorem solve_norm : ‖solve T Q c hc hQ‖ ≤ c⁻¹ :=
  (multiplier_norm (gramInversePath T Q c hc hQ)).trans (gramInversePath_norm T Q c hc hQ)

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The Gram path is smoothly parameterized in the uniform time norm. -/
theorem gramPath_contDiff (Qp : P → C(Icc (0 : ℝ) T, U →L[ℝ] E)) {n : ℕ∞ω}
    (hQp : ContDiff ℝ n Qp) : ContDiff ℝ n (fun x ↦ gramPath T (Qp x)) :=
  contDiff_compose (fun x ↦ adjointMap (Qp x)) Qp (contDiff_adjoint Qp hQp) hQp

/-- Inverse-path regularity follows from the constructed Banach-algebra unit. -/
private theorem gramInversePath_contDiff (Qp : P → C(Icc (0 : ℝ) T, U →L[ℝ] E))
    (hLower : ∀ x t v, c * ‖v‖ ^ 2 ≤ ‖Qp x t v‖ ^ 2) {n : ℕ∞ω}
    (hQp : ContDiff ℝ n Qp) :
    ContDiff ℝ n (fun x ↦ gramInversePath T (Qp x) c hc (hLower x)) := by
  have heq : (fun x ↦ gramInversePath T (Qp x) c hc (hLower x)) =
      Ring.inverse ∘ (fun x ↦ gramPath T (Qp x)) :=
    funext (fun x ↦ gramInversePath_eq_ringInverse T (Qp x) c hc (hLower x))
  rw [heq, contDiff_iff_contDiffAt]
  intro x
  exact (contDiffAt_ringInverse ℝ (R := C(Icc (0 : ℝ) T, U →L[ℝ] U))
    (gramPathUnit T (Qp x) c hc (hLower x))).comp x
    (gramPath_contDiff T Qp hQp).contDiffAt

/-- The constructed uniform-time solution is smoothly parameterized. -/
theorem solve_contDiff (Qp : P → C(Icc (0 : ℝ) T, U →L[ℝ] E))
    (hLower : ∀ x t v, c * ‖v‖ ^ 2 ≤ ‖Qp x t v‖ ^ 2) (f : P → C(Icc (0 : ℝ) T, U))
    {n : ℕ∞ω} (hQp : ContDiff ℝ n Qp) (hf : ContDiff ℝ n f) :
    ContDiff ℝ n (fun x ↦ solve T (Qp x) c hc (hLower x) (f x)) :=
  contDiff_apply (fun x ↦ gramInversePath T (Qp x) c hc (hLower x)) f
    (gramInversePath_contDiff T c hc Qp hLower hQp) hf

/-- The Gram coefficient has the uniform factorial product bound. -/
theorem gramPath_bound (Qp : P → C(Icc (0 : ℝ) T, U →L[ℝ] E)) (hQp : ContDiff ℝ ∞ Qp)
    (R C : ℝ) (hR : 0 ≤ R) (hC : 0 ≤ C)
    (hb : ∀ n x, ‖iteratedFDeriv ℝ n Qp x‖ ≤ C * majorant R 0 n) (n : ℕ) (x : P) :
    ‖iteratedFDeriv ℝ n (fun y ↦ gramPath T (Qp y)) x‖ ≤ (3 * C ^ 2) * majorant R 0 n := by
  have h := compose_bound (fun y ↦ adjointMap (Qp y)) Qp
    (contDiff_adjoint Qp hQp) hQp R C C hR hC hC 0 0
    (Euler.ContinuousPathComposition.adjoint_bound Qp hQp R C hR hC 0 hb) hb n x
  have he : 3 * C * C = 3 * C ^ 2 := by ring
  have hfun : (fun y ↦ gramPath T (Qp y)) =
      fun y ↦ compose (adjointMap (Qp y)) (Qp y) := by rfl
  exact (congrArg (fun g : P → C(Icc (0 : ℝ) T, U →L[ℝ] U) ↦
    ‖iteratedFDeriv ℝ n g x‖) hfun).trans_le
      (by simpa only [Nat.add_zero, he] using h)

end Euler.ContinuousGramPath
