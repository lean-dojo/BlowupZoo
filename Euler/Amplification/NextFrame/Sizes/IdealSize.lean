/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Amplification.Growth.NormalForm
import Mathlib.Algebra.Order.Star.Real

/-!
# Ideal primary sizes

The ideal primary size is `√(1+(σ²t²)²) Z(t)` for the scalar reference solution `Z`. It is
nondecreasing: in the normal form it is the weight `(1+(σ²t²)²)^{1/4}` times the amplitude.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 4.6.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 5.4 and 5.5.
-/

public section

noncomputable section


namespace Euler.PacketMovingFrame

open Set Euler.PacketGrowth

/-- The ideal primary size `√(1+(σ²t²)²) Z(t)` of the scalar reference
solution `Z`. -/
@[expose] def idealPrimarySize (σ : ℝ) (Z : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.sqrt (1+(σ^2*t^2)^2)*Z t

/-- `√(1+p²) ≤ 1+p ≤ 2√(1+p²)` for `p ≥ 0`. -/
theorem quadratic_weight_sqrt {p : ℝ} (hp : 0 ≤ p) :
    Real.sqrt (1+p^2) ≤ 1+p ∧ 1+p ≤ 2*Real.sqrt (1+p^2) := by
  constructor
  · exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith only [hp]⟩
  · have h1 : 1 ≤ Real.sqrt (1+p^2) := Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg p])
    have hp' : p ≤ Real.sqrt (1+p^2) := Real.le_sqrt_of_sq_le (by linarith)
    linarith only [h1, hp']

/-- The ideal physical primary size is nondecreasing, so it is bounded by twice its later size,
uniformly in the initial nonnegative scalar slope. -/
theorem idealPrimarySize_le_two_mul {σ s t : ℝ} {Z Z₁ : ℝ → ℝ}
    (hZ : ∀ t, 0 ≤ t → HasDerivAt Z (Z₁ t) t)
    (hfluxZ : ∀ t, 0 ≤ t → HasDerivAt (fun s ↦ (1 + (σ ^ 2 * s ^ 2) ^ 2) * Z₁ s)
      (2 * (1 - σ ^ 2 * (σ ^ 2 * t ^ 2)) * Z t) t)
    (hZ0 : Z 0 = 1) (hZ₁0 : 0 ≤ Z₁ 0) (hs : 0 ≤ s) (hst : s ≤ t) :
    idealPrimarySize σ Z s ≤ 2*idealPrimarySize σ Z t := by
  have hmono : idealPrimarySize σ Z s ≤ idealPrimarySize σ Z t :=
    scalarODE_size_monotoneOn hZ hfluxZ hZ0 hZ₁0 hs (hs.trans hst) hst
  have hpos : 0 ≤ idealPrimarySize σ Z t := mul_nonneg (Real.sqrt_nonneg _)
    (scalarODE_global_positive hZ hfluxZ hZ0 hZ₁0 t (hs.trans hst)).le
  linarith only [hmono, hpos]

end Euler.PacketMovingFrame
