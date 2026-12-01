/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Curl.GradientReflection

/-!
# Joint reflection on cylinder Sobolev spaces

A cylinder Sobolev field is stored as its array of weak derivatives indexed by words. Pulling back
by the joint negation `(y, θ) ↦ (-y, -θ)` multiplies the coordinate for a word of length `n` by
`(-1)ⁿ`. This pullback is a bounded involution `sobolevReflection` of the complete Sobolev space; it
commutes with truncation and anticommutes with each derivative. `oddReflection` is the signed
reflection whose fixed points are the odd velocity fields required in Lemma 3.3 (§3.6).

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.6: Lemma 3.3.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.5 and 10.
-/

public section

noncomputable section

namespace Euler.SobolevReflection

open Euler.LiftedGradientSpace Euler.PressureSpatialRegularity Euler.CylinderSobolevSpace
  Euler.CylinderReflection Euler.GradientReflection Euler.CylinderSobolev
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- Reflection of a derivative array includes the sign of each derivative word. -/
@[expose] def reflectionArrayOperator (q : ℕ) :
    SobolevSpace period q →L[ℝ] (SobolevWord q → LiftL2 period) :=
  ContinuousLinearMap.pi fun w ↦ ((-1 : ℝ) ^ w.1.val) •
    ((reflection period).toContinuousLinearMap.comp (wordOperator period w))

/-- The signed derivative array satisfies the strong-derivative compatibility. -/
theorem reflectionArray_mem (q : ℕ) (u : SobolevSpace period q) :
    reflectionArrayOperator period q u ∈ (sobolevSubspace period q).toSubmodule := by
  apply ClosedSubmodule.mem_iInf.mpr
  intro e
  have hd := word_hasDerivAt period u e.1.isLt e.2.1 e.2.2
  have hr :=
      (reflection_hasDerivAt period (standardDirection e.2.2) hd).const_smul ((-1 : ℝ) ^ e.1.val)
  change HasDerivAt
      (fun t ↦ translation period (translationPath period (standardDirection e.2.2) t)
    (((-1 : ℝ) ^ e.1.val) • reflection period (u.val (edgeParent e))))
    (((-1 : ℝ) ^ (e.1.val + 1)) • reflection period (u.val (edgeChild e))) 0
  convert! hr using 1
  · funext t
    rw [map_smul]
    rfl
  · simp only [pow_succ, mul_smul, neg_one_smul, smul_neg]
    rfl

/-- Joint pullback reflection as a bounded map of the complete Sobolev space. -/
@[expose] def sobolevReflection (q : ℕ) : SobolevSpace period q →L[ℝ] SobolevSpace period q :=
  (reflectionArrayOperator period q).codRestrict (sobolevSubspace period q).toSubmodule
    (reflectionArray_mem period q)

/-- The derivative coordinates of reflection have the alternating signs. -/
@[simp] theorem sobolevReflection_apply {q : ℕ} (u : SobolevSpace period q) (w : SobolevWord q) :
    (sobolevReflection period q u).val w = (-1 : ℝ) ^ w.1.val • reflection period (u.val w) := by
  rfl

/-- The underlying field is the L² pullback by joint negation. -/
@[simp] theorem value_sobolevReflection {q : ℕ} (u : SobolevSpace period q) :
    value period (sobolevReflection period q u) = reflection period (value period u) := by
  change (-1 : ℝ) ^ 0 • reflection period (value period u) = _
  simp

/-- Truncating the Sobolev order commutes with reflection. -/
theorem truncate_reflection {q : ℕ} (u : SobolevSpace period (q + 1)) :
    truncateOperator period q (sobolevReflection period (q + 1) u) =
      sobolevReflection period q (truncateOperator period q u) := by rfl

/-- Every coordinate derivative reverses sign under joint reflection. -/
theorem derivative_reflection {q : ℕ} (i : Fin 4) (u : SobolevSpace period (q + 1)) :
    derivativeOperator period q i (sobolevReflection period (q + 1) u) =
      -sobolevReflection period q (derivativeOperator period q i u) := by
  apply Subtype.ext
  funext w
  change (-1 : ℝ) ^ (w.1.val + 1) • reflection period (u.val (derivativeIndex i w)) =
    -((-1 : ℝ) ^ w.1.val • reflection period (u.val (derivativeIndex i w)))
  simp only [pow_succ, mul_smul, neg_one_smul, smul_neg]

/-- The symmetry whose fixed points are odd velocity fields. -/
@[expose] def oddReflection (q : ℕ) : SobolevSpace period q →L[ℝ] SobolevSpace period q :=
  -sobolevReflection period q

/-- Odd reflection is represented by minus the field at the reflected point. -/
@[simp] theorem oddReflection_apply {q : ℕ} (u : SobolevSpace period q) :
    oddReflection period q u = -sobolevReflection period q u := by rfl

/-- Signed reflection preserves the weak divergence constraint. -/
theorem oddReflection_divergenceFree {q : ℕ} (κ : ℝ) (m : ℝ^3) (u : SobolevSpace period q)
    (hu : value period u ∈ divergenceFreeSpace period κ m) :
    value period (oddReflection period q u) ∈ divergenceFreeSpace period κ m := by
  change -value period (sobolevReflection period q u) ∈ divergenceFreeSpace period κ m
  rw [value_sobolevReflection]
  exact (divergenceFreeSpace period κ m).neg_mem (divergenceFreeSpace_reflection_mem period κ m hu)

end Euler.SobolevReflection
