/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import CAS.Notation

public import Euler.Packets.Primary.Construction.NormalizedPrimary
import CAS.Continuum.Interval.Inclusion.Elementary
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# The rank-one shear at zero phase

On the history interval the compact primary vanishes on the zero phase, since `f_δ(0) = 0`, so
its gradient there is a rank-one matrix `c v ⊗ m` coming from the angular derivative alone.
`rankOne_normalized` writes such a matrix with the unit vectors `unit v` and `unit m`, moving the
norms into the scalar.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.2.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.1, 1.2 and 13.1.
-/

public section

noncomputable section

namespace Euler.PacketPrimaryShear

open Set Filter InnerProductSpace ContinuousLinearMap Euler.PacketNormalizedPrimary
open scoped ContDiff

/-- Rewrite `c v ⊗ m` with the normalized vectors `unit v` and `unit m`. -/
theorem rankOne_normalized (c : ℝ) (v m : ℝ^3) (hv : v ≠ 0) (hm : m ≠ 0) :
    c • rankOne ℝ v m =
      (c*(‖m‖*‖v‖)) • rankOne ℝ (unit v) (unit m) := by
  apply ContinuousLinearMap.ext
  intro x
  simp only [smul_apply, rankOne_apply, unit, real_inner_smul_left, smul_smul]
  congr 1
  field_simp [norm_ne_zero_iff.mpr hv, norm_ne_zero_iff.mpr hm]

end Euler.PacketPrimaryShear
