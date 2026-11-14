/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.LocalTheory.Stability.H3

/-!
# Restricting an Euler evolution in time

An ordinary Euler evolution on `[0, T]` restricts to any initial interval `[0, S]`. The
restriction has the same initial value, and the reference size of the original solution
still bounds every restricted velocity. The continuation arguments of §6.3 use this to
compare solutions on common intervals.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 6.3.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 20.
-/

public section

noncomputable section

namespace EulerOrdinarySobolev.Evolution

open Set Filter Euler.TimeIntervalRestriction
open scoped Topology

variable {T : ℝ} {hT : 0 ≤ T} (U : Evolution T hT)
  (S : ℝ) (hS : 0 ≤ S) (hST : S ≤ T)

/-- The restriction of an evolution on `[0, T]` to `[0, S]` with `S ≤ T`. -/
@[expose] def restrictTime : Evolution S hS where
  velocity t := U.velocity (initialInclusion T S hST t)
  pressureForce t := U.pressureForce (initialInclusion T S hST t)
  velocity_continuous n := (U.velocity_continuous n).comp (initialInclusion T S hST).continuous
  pressure_continuous n := (U.pressure_continuous n).comp (initialInclusion T S hST).continuous
  solenoidal t := U.solenoidal (initialInclusion T S hST t)
  gradient t := U.gradient (initialInclusion T S hST t)
  time_law t ht x := by
    have htT : t ∈ Ioo (0 : ℝ) T := ⟨ht.1, ht.2.trans_le hST⟩
    have hd := U.time_law t htT x
    apply hd.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr
    rw [projIcc_of_mem hS ⟨hr.1.le, hr.2.le⟩,
      projIcc_of_mem hT ⟨hr.1.le, hr.2.le.trans hST⟩]
    rfl

/-- The restriction has the same initial velocity. -/
theorem restrictTime_initial :
    (U.restrictTime S hS hST).velocity ⟨0, le_rfl, hS⟩ = U.velocity ⟨0, le_rfl, hT⟩ := by rfl

/-- The reference word bound of the original evolution holds for the restriction. -/
theorem restrictTime_referenceWordBound (t : Icc (0 : ℝ) S) :
    WordBound 4 U.referenceSize ((U.restrictTime S hS hST).velocity t) :=
  U.referenceWordBound (initialInclusion T S hST t)

end EulerOrdinarySobolev.Evolution
