/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

public import Euler.Analysis.Smooth.L2.GevreyCalculus

/-!
# L² bounds from compact support

A smooth field supported in a set `K` of finite measure, with sup bounds `C Rⁿ (n!)²` on its
derivative tensors, has `L²` jet bounds with constant `C·√|K|`.
`Euler.Construction.Base.Euler.Regularity.Gevrey` uses this for the `L²` jet bounds of the base
datum of §5.1, which is supported in the ball of radius `2`.

## Main results

* `EulerLpTranslation.SmoothL2Field.hasJetBound_of_support_sup`

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 5.1.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 16.1.
-/

public section

noncomputable section

namespace EulerLpTranslation.SmoothL2Field

open Set MeasureTheory Euler.Gevrey

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A field supported in a set of finite measure with sup bounds `C Rⁿ` on its derivative
tensors has L² jet bounds with constant `C` times the square root of the volume. -/
theorem hasJetBound_of_support_sup (A : SmoothL2Field V) (K : Set ℝ^3)
    (hK : volume K ≠ ⊤) (hs : tsupport A.field ⊆ K)
    (C R : ℝ) (hC : 0 ≤ C) (hR : 0 ≤ R) (hb : HasSupBound A.field C R) :
    A.HasJetBound (C*(volume K).toReal^(1/2 : ℝ)) R := by
  intro n
  have hzero : ∀ x ∉ K, iteratedFDeriv ℝ n A.field x=0 := by
    intro x hx
    by_contra hn
    exact hx (hs (support_iteratedFDeriv_subset n hn))
  have h := EulerMeanBoundary.lpNorm_le_bound_volume (iteratedFDeriv ℝ n A.field)
    (A.integrable n).aestronglyMeasurable K hK (C*R^n*(n.factorial : ℝ)^2)
    (by positivity) (hb n) hzero 2
  rw [norm_jetLp,toReal_eLpNorm]
  convert h using 1
  norm_num
  ring

end EulerLpTranslation.SmoothL2Field
