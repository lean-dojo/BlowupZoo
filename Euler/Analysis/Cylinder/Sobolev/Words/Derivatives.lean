/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Cylinder.Sobolev.Operators

/-!
# Coordinate derivatives and truncations between Sobolev spaces

For each coordinate direction, `derivativeOperator` maps `SobolevSpace (q + 1)` to `SobolevSpace q`
by shifting the derivative words, and `truncateOperator` forgets the top order. Both act by moving
array coordinates, so they are bounded with norm at most one and commute with translations.

## Main definitions

* `truncateIndex`: an old word viewed in the next Sobolev order
* `derivativeIndex`: appending a direction indexes a derivative of the corresponding underlying
  derivative field
* `truncateOperator`: continuous truncation forgets the highest derivative level
* `derivativeOperator`: a coordinate derivative is a bounded map from H^(q+1) to H^q

## Main results

* `truncateOperator_bound`: truncation is contractive in the complete derivative-array norm
* `derivativeOperator_bound`: one coordinate derivative has operator bound one between successive
  Sobolev levels
* `value_truncateOperator`: truncation leaves the underlying L² field unchanged
* `derivativeOperator_hasDerivAt`: the derivative operator really differentiates the underlying L²
  translation orbit

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.CylinderSobolevSpace

open Euler.LiftedGradientSpace Euler.PressureSpatialRegularity Euler.CylinderSobolev
open scoped Topology

/-- An old word viewed in the next Sobolev order. -/
@[expose] def truncateIndex {q : ℕ} (w : SobolevWord q) : SobolevWord (q + 1) :=
  ⟨⟨w.1.val, Nat.lt_succ_of_lt w.1.isLt⟩, w.2⟩

/-- Appending a direction indexes a derivative of the corresponding underlying derivative field. -/
@[expose] def derivativeIndex {q : ℕ} (i : Fin 4) (w : SobolevWord q) : SobolevWord (q + 1) :=
  ⟨⟨w.1.val + 1, Nat.succ_lt_succ w.1.isLt⟩, Fin.snoc w.2 i⟩

variable (period : ℝ) [Fact (0 < period)]

/-- Continuous truncation forgets the highest derivative level. -/
@[expose] def truncateOperator (q : ℕ) : SobolevSpace period (q + 1) →L[ℝ] SobolevSpace period q :=
  ((ContinuousLinearMap.pi (fun w : SobolevWord q ↦
    ContinuousLinearMap.proj (truncateIndex w))).comp (arrayOperator period (q + 1))).codRestrict
    (sobolevSubspace period q).toSubmodule (by
      intro u
      apply ClosedSubmodule.mem_iInf.mpr
      intro e
      exact word_hasDerivAt period u (Nat.lt_succ_of_lt e.1.isLt) e.2.1 e.2.2)

/-- A coordinate derivative is a bounded map from H^(q+1) to H^q. -/
@[expose] def derivativeOperator (q : ℕ) (i : Fin 4) :
    SobolevSpace period (q + 1) →L[ℝ] SobolevSpace period q :=
  ((ContinuousLinearMap.pi (fun w : SobolevWord q ↦
    ContinuousLinearMap.proj (derivativeIndex i w))).comp
        (arrayOperator period (q + 1))).codRestrict
    (sobolevSubspace period q).toSubmodule (by
      intro u
      apply ClosedSubmodule.mem_iInf.mpr
      intro e
      have hd := word_hasDerivAt period u (Nat.succ_lt_succ e.1.isLt) (Fin.snoc e.2.1 i) e.2.2
      change HasDerivAt (fun t ↦ translation period
        (translationPath period (standardDirection e.2.2) t)
        (u.val (derivativeIndex i (edgeParent e))))
        (u.val (derivativeIndex i (edgeChild e))) 0
      simpa only [word, derivativeIndex, edgeParent, edgeChild, Fin.cons_snoc_eq_snoc_cons]
          using hd)

/-- Truncation acts by inclusion of derivative-word coordinates. -/
@[simp]
theorem truncateOperator_apply {q : ℕ} (u : SobolevSpace period (q + 1)) (w : SobolevWord q) :
    (truncateOperator period q u).val w = u.val (truncateIndex w) := by rfl

/-- A derivative acts by appending its direction to each word. -/
@[simp]
theorem derivativeOperator_apply {q : ℕ} (i : Fin 4) (u : SobolevSpace period (q + 1))
    (w : SobolevWord q) :
    (derivativeOperator period q i u).val w = u.val (derivativeIndex i w) := by rfl

/-- Truncation is contractive in the complete derivative-array norm. -/
theorem truncateOperator_bound {q : ℕ} (u : SobolevSpace period (q + 1)) :
    ‖truncateOperator period q u‖ ≤ ‖u‖ := by
  change ‖(truncateOperator period q u).val‖ ≤ _
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg u)).mpr
  intro w
  exact word_norm_le period u (truncateIndex w)

/-- One coordinate derivative has operator bound one between successive Sobolev levels. -/
theorem derivativeOperator_bound {q : ℕ} (i : Fin 4) (u : SobolevSpace period (q + 1)) :
    ‖derivativeOperator period q i u‖ ≤ ‖u‖ := by
  change ‖(derivativeOperator period q i u).val‖ ≤ _
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg u)).mpr
  intro w
  exact word_norm_le period u (derivativeIndex i w)

/-- Truncation leaves the underlying L² field unchanged. -/
@[simp]
theorem value_truncateOperator {q : ℕ} (u : SobolevSpace period (q + 1)) :
    value period (truncateOperator period q u) = value period u := by rfl

/-- The derivative operator really differentiates the underlying L² translation orbit. -/
theorem derivativeOperator_hasDerivAt {q : ℕ} (i : Fin 4) (u : SobolevSpace period (q + 1)) :
    HasDerivAt (fun t ↦ translation period (translationPath period (standardDirection i) t)
      (value period u)) (value period (derivativeOperator period q i u)) 0 := by
  have hd := word_hasDerivAt period u (Nat.zero_lt_succ q) Fin.elim0 i
  have hw : Fin.cons i (Fin.elim0 : Fin 0 → Fin 4) =
      Fin.snoc (α := fun _ : Fin 1 ↦ Fin 4) (Fin.elim0 : Fin 0 → Fin 4) i := by
    funext j
    fin_cases j
    rfl
  change HasDerivAt (fun t ↦ translation period (translationPath period (standardDirection i) t)
    (u.val (emptyWord (q + 1)))) (u.val (derivativeIndex i (emptyWord q))) 0
  simpa only [word, emptyWord, derivativeIndex, hw] using hd

end Euler.CylinderSobolevSpace
