/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Smoothness of implicitly defined solutions

If a continuous `Y` satisfies `G(Y(x)) = H(x)` with `G` and `H` of class `Cⁿ` and `DG(Y(x))`
invertible, then `Y` is `Cⁿ` at `x`. The proof uses the local inverse theorem, so regularity is
proved for a given solution and no new solution is constructed.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

open Filter Function
open scoped Topology ContDiff

namespace Euler.SmoothImplicitLift

variable {P E F : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A continuous solution of `G ∘ Y = H` with invertible `DG` has the regularity of `G` and `H`. -/
theorem contDiffAt_of_identity
    (Y : P → E) (G : E → F) (H : P → F) (x : P) (n : ℕ∞ω)
    (hn : n ≠ 0) (hY : ContinuousAt Y x)
    (hG : ContDiffAt ℝ n G (Y x)) (hH : ContDiffAt ℝ n H x)
    (L : E ≃L[ℝ] F) (hL : HasFDerivAt G (L : E →L[ℝ] F) (Y x))
    (heq : ∀ y, G (Y y) = H y) : ContDiffAt ℝ n Y x := by
  let J := hG.localInverse hL hn
  have hJ : ContDiffAt ℝ n J (H x) := by
    rw [← heq x]
    exact hG.to_localInverse hL hn
  have hleft : ∀ᶠ z in 𝓝 (Y x), J (G z) = z :=
    (hG.hasStrictFDerivAt' hL hn).eventually_left_inverse
  have he : Y =ᶠ[𝓝 x] J ∘ H := by
    filter_upwards [hY.tendsto.eventually hleft] with y hy
    change Y y = J (H y)
    rw [← heq y]
    exact hy.symm
  exact (hJ.comp x hH).congr_of_eventuallyEq he

end Euler.SmoothImplicitLift
