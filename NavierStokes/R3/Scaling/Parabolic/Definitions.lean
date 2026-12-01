/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.R3.Scaling.Viscosity
import PDE.Common.Euclidean
import CAS.CEGA

/-!
# The parabolic compression maps

The periodic corollary (Corollary 10.6) compresses the whole-space flow of
Theorem 1.1 by a factor `l > 1` while keeping the singular time at one. The
clock `clock l t = l²(t - 1) + 1` fixes time one and starts at `1 - l⁻²`, and
`pull a l g (t, x) = a • g (clock l t, l • x)`. Velocity, pressure and force are
pulled back with amplitudes `l`, `l²` and `l³`. Velocity and pressure are first
extended by zero before time zero (`zeroBefore`), so the compressed flow starts from
rest. The flow of Theorem 1.1 vanishes for `|t| ≤ 3/8`, so the extension stays smooth
across time zero (`zeroBefore_smooth_on`).

## Main definitions

* `zeroBefore`: extension by zero before time zero.
* `clock`: the affine clock `l²(t - 1) + 1`.
* `pull`: the affine time change with spatial dilation and amplitude.
* `velocity`, `pressure`, `force`: the compressed fields.

## Main results

* `zeroBefore_smooth_on`: the zero extension is smooth across time zero.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Corollary 10.6, first paragraph: the compressed fields.
-/

noncomputable section

namespace NavierStokesR3.ParabolicScaling

open ProblemStatement Set Filter
open scoped ContDiff Topology

/-- Keep the original field at nonnegative times and use zero before time zero. -/
def zeroBefore {V : Type*} [Zero V] (g : SpaceTime → V) (z : SpaceTime) : V :=
  if 0 ≤ z.1 then g z else 0

/-- `zeroBefore g` equals `g` at nonnegative times. -/
theorem zeroBefore_eq_of_nonneg {V : Type*} [Zero V] (g : SpaceTime → V)
    {z : SpaceTime} (hz : 0 ≤ z.1) : zeroBefore g z = g z := by
  simp only [zeroBefore, ite_eq_left hz]

/-- `zeroBefore g` vanishes at negative times. -/
theorem zeroBefore_eq_zero_of_neg {V : Type*} [Zero V] (g : SpaceTime → V)
    {z : SpaceTime} (hz : z.1 < 0) : zeroBefore g z = 0 := by
  simp only [zeroBefore, ite_eq_right (not_le.mpr hz)]

/-- `zeroBefore g` agrees with `g` near every point of positive time. -/
theorem zeroBefore_eventuallyEq_of_pos {V : Type*} [Zero V] (g : SpaceTime → V)
    {z : SpaceTime} (hz : 0 < z.1) : zeroBefore g =ᶠ[𝓝 z] g := by
  filter_upwards [continuous_fst.continuousAt.eventually_const_lt hz] with y hy
  exact zeroBefore_eq_of_nonneg g hy.le

/-- If `g` vanishes for `|t| ≤ 3/8`, then `zeroBefore g` vanishes up to time `3/8`. -/
theorem zeroBefore_eq_zero_of_le {V : Type*} [Zero V] {g : SpaceTime → V}
    (hzero : ∀ t : ℝ, |t| ≤ 3 / 8 → ∀ x : ℝ^3, g (t, x) = 0)
    {z : SpaceTime} (hz : z.1 ≤ 3 / 8) : zeroBefore g z = 0 := by
  by_cases ht : 0 ≤ z.1
  · rw [zeroBefore_eq_of_nonneg g ht]
    exact hzero z.1 (by rwa [abs_of_nonneg ht]) z.2
  · simp only [zeroBefore, ite_eq_right ht]

/-- If `g` vanishes for `|t| ≤ 3/8`, then `zeroBefore g` vanishes near every point before
time `3/8`. -/
theorem zeroBefore_eventuallyEq_zero {V : Type*} [Zero V] {g : SpaceTime → V}
    (hzero : ∀ t : ℝ, |t| ≤ 3 / 8 → ∀ x : ℝ^3, g (t, x) = 0)
    {z : SpaceTime} (hz : z.1 < 3 / 8) :
    zeroBefore g =ᶠ[𝓝 z] (fun _ ↦ 0) := by
  filter_upwards [continuous_fst.continuousAt.eventually_lt_const hz] with y hy
  exact zeroBefore_eq_zero_of_le hzero hy.le

/-- Extending by zero is smooth even at time zero, because the field vanishes
on a fixed interval there. -/
theorem zeroBefore_smooth_on {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : SpaceTime → V} (hg : ContDiffOn ℝ ∞ g preSingularDomain)
    (hzero : ∀ t : ℝ, |t| ≤ 3 / 8 → ∀ x : ℝ^3, g (t, x) = 0) :
    ContDiffOn ℝ ∞ (zeroBefore g) (Iio 1 ×ˢ univ) := by
  intro z hz
  by_cases ht : z.1 < 3 / 8
  · exact (contDiffAt_const.congr_of_eventuallyEq
      (zeroBefore_eventuallyEq_zero hzero ht)).contDiffWithinAt
  · have htpos : 0 < z.1 := by linarith
    have hdomain : preSingularDomain ∈ 𝓝 z := by
      filter_upwards [continuous_fst.continuousAt.eventually_const_lt htpos,
        continuous_fst.continuousAt.eventually_lt_const hz.1] with y hy0 hy1
      exact ⟨⟨hy0.le, hy1⟩, mem_univ _⟩
    exact ((hg.contDiffAt hdomain).congr_of_eventuallyEq
      (zeroBefore_eventuallyEq_of_pos g htpos)).contDiffWithinAt

/-- The affine clock sends time one to itself and starts at `1-l⁻²`. -/
def clock (l t : ℝ) : ℝ := l ^ 2 * (t - 1) + 1

/-- Simultaneous affine time change, spatial dilation, and amplitude change. -/
def pull {V : Type*} [SMul ℝ V] (a l : ℝ) (g : SpaceTime → V) : SpaceTime → V :=
  fun z ↦ a • g (clock l z.1, l • z.2)

/-- The compressed velocity `l • u (l²(t-1)+1, l x)`, with `u` extended by zero before time zero. -/
def velocity (l : ℝ) (u : VelocityField) : VelocityField :=
  pull l l (zeroBefore u)

/-- The compressed pressure `l² • p (l²(t-1)+1, l x)`, with `p` extended by zero before time
zero. -/
def pressure (l : ℝ) (p : PressureField) : PressureField :=
  pull (l ^ 2) l (zeroBefore p)

/-- The compressed force `l³ • f (l²(t-1)+1, l x)`. -/
def force (l : ℝ) (f : VelocityField) : VelocityField :=
  pull (l ^ 3) l f

/-- The clock maps times before one to times before one. -/
theorem clock_lt_one {l t : ℝ} (hl : 0 < l) (ht : t < 1) : clock l t < 1 := by
  dsimp [clock]
  nlinarith [sq_pos_of_pos hl]

/-- For `l ≥ 1` the clock sends time zero to a nonpositive time. -/
theorem clock_zero_nonpos {l : ℝ} (hl : 1 ≤ l) : clock l 0 ≤ 0 := by cas

end NavierStokesR3.ParabolicScaling
