/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Sobolev.Composition.TranslationDifferentiation

/-!
# Restriction between cylinder Sobolev orders

For `q ≤ p` the space `H^p` of cylinder fields maps into `H^q` by forgetting the derivative
coordinates of length above `q`. This bounded restriction `restrictOperator` has norm at most one,
keeps the underlying `L²` value, and is compatible with composition, truncation and differentiation.
These are the bookkeeping facts used to compare the correction of Lemma 3.3 (§3.6) at different
orders.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.6: Lemma 3.3.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.5 and 10.
-/

public section

noncomputable section

namespace Euler.CylinderSobolevSpace


open scoped Topology

/-- The same derivative word at a larger Sobolev order. -/
@[expose] def restrictIndex {p q : ℕ} (h : q ≤ p) (w : SobolevWord q) : SobolevWord p :=
  ⟨⟨w.1.val, Nat.lt_of_lt_of_le w.1.isLt (Nat.succ_le_succ h)⟩, w.2⟩

variable (period : ℝ) [Fact (0 < period)]

/-- Restriction is a bounded linear map between the complete Sobolev spaces. -/
@[expose]
def restrictOperator {p q : ℕ} (h : q ≤ p) : SobolevSpace period p →L[ℝ] SobolevSpace period q :=
  ((ContinuousLinearMap.pi (fun w : SobolevWord q ↦
    ContinuousLinearMap.proj (restrictIndex h w))).comp (arrayOperator period p)).codRestrict
    (sobolevSubspace period q).toSubmodule (by
      intro u
      apply ClosedSubmodule.mem_iInf.mpr
      intro e
      exact word_hasDerivAt period u (Nat.lt_of_lt_of_le e.1.isLt h) e.2.1 e.2.2)

/-- Each derivative coordinate of the restriction is the same word's coordinate at order `p`. -/
@[simp] theorem restrictOperator_apply {p q : ℕ} (h : q ≤ p) (u : SobolevSpace period p)
    (w : SobolevWord q) :
    (restrictOperator period h u).val w = u.val (restrictIndex h w) := by rfl

/-- Restriction keeps the underlying `L²` field. -/
@[simp] theorem value_restrictOperator {p q : ℕ} (h : q ≤ p) (u : SobolevSpace period p) :
    value period (restrictOperator period h u) = value period u := by rfl

/-- Restriction does not increase the Sobolev norm. -/
theorem restrictOperator_bound {p q : ℕ} (h : q ≤ p) (u : SobolevSpace period p) :
    ‖restrictOperator period h u‖ ≤ ‖u‖ := by
  change ‖(restrictOperator period h u).val‖ ≤ _
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg u)).mpr
  intro w
  exact word_norm_le period u (restrictIndex h w)

/-- Restriction to the same order is the identity. -/
@[simp] theorem restrictOperator_self {q : ℕ} (u : SobolevSpace period q) :
    restrictOperator period (le_refl q) u = u := by rfl

/-- Two successive restrictions are one restriction. -/
@[simp] theorem restrictOperator_comp {p q r : ℕ} (hqp : q ≤ p) (hrq : r ≤ q)
    (u : SobolevSpace period p) :
    restrictOperator period hrq (restrictOperator period hqp u) =
      restrictOperator period (hrq.trans hqp) u := by rfl

/-- Restriction after a one-step truncation is a single restriction. -/
@[simp] theorem restrictOperator_truncate {p q : ℕ} (h : q ≤ p) (u : SobolevSpace period (p + 1)) :
    restrictOperator period h (truncateOperator period p u) =
      restrictOperator period (by omega : q ≤ p + 1) u := by rfl

/-- Truncation after a restriction is a single restriction. -/
@[simp] theorem truncate_restrictOperator {p q : ℕ} (h : q + 1 ≤ p) (u : SobolevSpace period p) :
    truncateOperator period q (restrictOperator period h u) =
      restrictOperator period (by omega : q ≤ p) u := by rfl

/-- Restriction and spatial differentiation commute. -/
theorem restrictOperator_derivative {p q : ℕ} (h : q ≤ p) (i : Fin 4)
    (u : SobolevSpace period (p + 1)) :
    restrictOperator period h (derivativeOperator period p i u) =
      derivativeOperator period q i (restrictOperator period (Nat.succ_le_succ h) u) := by rfl

end Euler.CylinderSobolevSpace
