/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# A smooth partition of unity of the open time interval `(0, 1)`

## Motivation

How can the open time interval `(0, 1)` be cut into slabs by smooth functions of time that sum
to one, each of them zero near the times `0` and `1`? The results that use this module answer
question `analytic` (Hou's third question, "Could this blowup be built with a real-analytic
force?", thought experiment `analytic-force`). The folder answers it with companion flows: on
each slab, velocity and pressure of a flow of Theorem 1.1 are replaced by Gaussian averages in
space with a small positive width, one width per slab. The functions `bump n` of this module are
the slabs, and the functions `wide n` are the cutoffs in time that `Companion.lean` applies to a
field before the average. The module is general analysis and has no fluid equations in it.

## The idea

The interval `(0, 1)` is covered by smooth bumps with values in `[0, 1]`, indexed by the
integers. Each of them vanishes outside a compact interval inside the open interval `(0, 1)`,
and they sum to one at every time of `(0, 1)`. At most two of them are not zero at any time. In
Lean the bumps are the functions `bump n : ℝ → ℝ`. The file also defines wider functions
`wide n` of the same kind, with `wide n t = 1` where `bump n t ≠ 0`.

The construction: let `S` be `Real.smoothTransition` and `ψ s = S (s + 1) - S s`. For `0 < t < 1`,
`bump n t = ψ (log (t / (1 - t)) - n)`, and `bump n t = 0` for the other `t`. The function
`wide n` is the sum of `bump (n - 1)`, `bump n` and `bump (n + 1)`. The bump number `n` is not zero
only where `n - 1 < log (t / (1 - t)) < n + 1`; so the bumps with large `|n|` live near the ends of
the interval (`exists_Icc_natAbs_le`).

In the variable `s = log (t / (1 - t))` the bumps are the translates `ψ (s - n)` of one profile,
and `ψ u + ψ (u - 1) = 1` for `0 ≤ u ≤ 1`. With `u` the fractional part of `s`, this is the
sum of the two bumps that can be different from zero, so the sum of all bumps is one.

## Main results

* **definition** `NavierStokes.AnalyticForce.bump n`: the bump number `n`.
* **definition** `NavierStokes.AnalyticForce.wide n`: the wide bump number `n`.
* **general lemma** `NavierStokes.AnalyticForce.contDiff_bump`, `contDiff_wide`: for every integer
  `n`, the bumps and the wide bumps are smooth on the whole line.
* **general lemma** `NavierStokes.AnalyticForce.bump_nonneg`, `bump_le_one`: the values of the bumps
  are in `[0, 1]`.
* **general lemma** `NavierStokes.AnalyticForce.exists_Icc_bump`, `exists_Icc_wide`: each of them
  vanishes outside a compact interval `[a, b]` with `0 < a < b < 1`.
* **general lemma** `NavierStokes.AnalyticForce.hasCompactSupport_bump`, `bump_eq_zero`,
  `wide_eq_zero`: a bump has compact support, and bumps and wide bumps vanish outside `(0, 1)`.
* **general lemma** `NavierStokes.AnalyticForce.hasSum_bump`, `tsum_bump`: the bumps sum to one at
  every time of `(0, 1)`.
* **general lemma** `NavierStokes.AnalyticForce.exists_bump_ne_zero`, `eventually_bump_eq_zero`: at
  every time of `(0, 1)` some bump `n` is not zero, and near that time only the bumps `n - 1`, `n`,
  `n + 1` can be different from zero.
* **general lemma** `NavierStokes.AnalyticForce.exists_Icc_natAbs_le`: for every `j`, the bumps with
  index `|n| < j` vanish outside a compact interval inside `(0, 1)`.
* **general lemma** `NavierStokes.AnalyticForce.exists_finset_bump`: near every time of `(0, 1)`,
  the bumps outside one finite set of indices vanish and the bumps of this set sum to one.
* **general lemma** `NavierStokes.AnalyticForce.wide_eq_one`, `wide_pos`: `wide n t = 1` where
  `bump n t ≠ 0`, and `wide n t > 0` where one of `bump (n - 1)`, `bump n`, `bump (n + 1)` is not
  zero.

## Relations

The module imports only Mathlib and does not mention the equations. From Mathlib,
`Real.smoothTransition` is the smooth step of the profile (its lemmas `contDiff`, `monotone`,
`nonneg`, `le_one`, `zero_of_nonpos` and `one_of_one_le` are used); `Real.log` is the time change;
`hasSum_sum_of_ne_finset_zero` turns the sum over the integers into a finite sum.

Later modules of this folder: `Companion.lean` builds the corrections of the companion with `bump`
and `wide` and uses `contDiff_bump`, `contDiff_wide`, `hasCompactSupport_bump`, `exists_Icc_wide`,
`bump_eq_zero`, `wide_eq_zero`, `wide_eq_one`, `wide_pos`, `exists_bump_ne_zero`,
`eventually_bump_eq_zero` and `exists_Icc_natAbs_le`. `Analytic.lean` uses `exists_finset_bump`,
`wide_eq_one` and `contDiff_bump`. `UniformAnalytic.lean` uses `bump_nonneg`, `bump_le_one`,
`contDiff_bump` and `hasCompactSupport_bump`. `Theorem.lean` uses `exists_Icc_wide`. `hasSum_bump`,
`tsum_bump` and `exists_Icc_bump` are used inside this module (for `wide_eq_one`,
`exists_bump_ne_zero`, `hasCompactSupport_bump` and `contDiff_bump`).

## What stays open

* The module proves that the bumps are smooth. It asserts no analyticity in time for them.
* No bound for the derivatives of `bump n` or `wide n` is stated, and none that is uniform in `n`.
* The partition is one fixed partition of the interval `(0, 1)`. Other intervals, other profiles
  and other time changes are not treated.
* `exists_Icc_bump`, `exists_Icc_wide` and `exists_Icc_natAbs_le` give the existence of the
  interval `[a, b]`. The statements do not record the endpoints; the proofs take values of
  `sig s = exp s / (1 + exp s)`, the inverse of the time change.
-/

noncomputable section

open Set
open scoped ContDiff Topology

namespace NavierStokes.AnalyticForce

/-! ### The profile -/

/-- The profile `ψ s = S (s + 1) - S s`, where `S` is `Real.smoothTransition`. -/
private def profile (s : ℝ) : ℝ :=
  Real.smoothTransition (s + 1) - Real.smoothTransition s

/-- The profile is smooth. -/
private theorem contDiff_profile : ContDiff ℝ ∞ profile :=
  (Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)).sub
    Real.smoothTransition.contDiff

/-- The profile is nonnegative. -/
private theorem profile_nonneg (s : ℝ) : 0 ≤ profile s :=
  sub_nonneg.2 (Real.smoothTransition.monotone (by linarith))

/-- The profile is at most one. -/
private theorem profile_le_one (s : ℝ) : profile s ≤ 1 := by
  have h1 := Real.smoothTransition.le_one (s + 1)
  have h2 := Real.smoothTransition.nonneg s
  rw [profile]
  linarith

/-- The profile is not zero only on the open interval `(-1, 1)`. -/
private theorem lt_of_profile_ne_zero {s : ℝ} (h : profile s ≠ 0) : -1 < s ∧ s < 1 := by
  refine ⟨lt_of_not_ge fun h1 ↦ h ?_, lt_of_not_ge fun h1 ↦ h ?_⟩
  · rw [profile, Real.smoothTransition.zero_of_nonpos (x := s + 1) (by linarith),
      Real.smoothTransition.zero_of_nonpos (x := s) (by linarith), sub_zero]
  · rw [profile, Real.smoothTransition.one_of_one_le (x := s + 1) (by linarith),
      Real.smoothTransition.one_of_one_le h1, sub_self]

/-- For `0 ≤ u ≤ 1`, the profile and its translate by one sum to one at `u`. -/
private theorem profile_add_profile {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    profile u + profile (u - 1) = 1 := by
  rw [profile, profile, sub_add_cancel,
    Real.smoothTransition.one_of_one_le (x := u + 1) (by linarith),
    Real.smoothTransition.zero_of_nonpos (x := u - 1) (by linarith)]
  ring

/-! ### The time change -/

/-- The time change `lam t = log (t / (1 - t))`, used for `0 < t < 1`. -/
private def lam (t : ℝ) : ℝ :=
  Real.log (t / (1 - t))

/-- The inverse `sig s = exp s / (1 + exp s)` of the time change. -/
private def sig (s : ℝ) : ℝ :=
  Real.exp s / (1 + Real.exp s)

/-- The values of `sig` are positive. -/
private theorem sig_pos (s : ℝ) : 0 < sig s :=
  div_pos (Real.exp_pos s) (by positivity)

/-- The values of `sig` are less than one. -/
private theorem sig_lt_one (s : ℝ) : sig s < 1 := by
  rw [sig, div_lt_one (by positivity)]
  linarith

/-- The function `sig` is strictly increasing. -/
private theorem sig_lt_sig {c d : ℝ} (h : c < d) : sig c < sig d := by
  rw [sig, sig, div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith [Real.exp_lt_exp.2 h]

/-- For `0 < t < 1`, `lam t < s` exactly when `t < sig s`. -/
private theorem lam_lt_iff {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (s : ℝ) : lam t < s ↔ t < sig s := by
  have h1 : 0 < 1 - t := sub_pos.2 ht.2
  rw [lam, Real.log_lt_iff_lt_exp (div_pos ht.1 h1), div_lt_iff₀ h1, sig,
    lt_div_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

/-- The time change is smooth at every `t` with `0 < t < 1`. -/
private theorem contDiffAt_lam {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : ContDiffAt ℝ ∞ lam t :=
  (contDiffAt_id.div (contDiffAt_const.sub contDiffAt_id) (sub_pos.2 ht.2).ne').log
    (div_pos ht.1 (sub_pos.2 ht.2)).ne'

/-! ### The bumps -/

/-- The bump number `n`. For `0 < t < 1` it is `ψ (log (t / (1 - t)) - n)`, where
`ψ s = S (s + 1) - S s` and `S` is `Real.smoothTransition`. For the other `t` it is zero. -/
def bump (n : ℤ) (t : ℝ) : ℝ :=
  if t ∈ Ioo (0 : ℝ) 1 then profile (lam t - n) else 0

/-- The value of a bump at a time `t` with `0 < t < 1`. -/
private theorem bump_of_mem (n : ℤ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    bump n t = profile (lam t - n) :=
  ite_eq_left ht

/-- A bump vanishes outside the open interval `(0, 1)`.

Why it matters: a sum with the factors `bump n` vanishes at the times outside `(0, 1)`;
`Companion.lean` uses this for the corrections (`velCorr_eq_zero`).

Proof idea: this is the second case of the definition of `bump`. -/
theorem bump_eq_zero {n : ℤ} {t : ℝ} (ht : t ∉ Ioo (0 : ℝ) 1) : bump n t = 0 :=
  ite_eq_right ht

/-- A bump is nonnegative.

Why it matters: with `bump_le_one` it gives `|bump n t| ≤ 1`, the bound for the factors
`bump n t` in `UniformAnalytic.lean`.

Proof idea: `Real.smoothTransition` is monotone, so the profile `S (s + 1) - S s` is nonnegative. -/
theorem bump_nonneg (n : ℤ) (t : ℝ) : 0 ≤ bump n t := by
  rw [bump]
  split_ifs
  exacts [profile_nonneg _, le_rfl]

/-- A bump is at most one.

Why it matters: with `bump_nonneg` it gives `|bump n t| ≤ 1`, the bound for the factors
`bump n t` in `UniformAnalytic.lean`.

Proof idea: `S (s + 1) ≤ 1` and `S s ≥ 0` for `S = Real.smoothTransition`. -/
theorem bump_le_one (n : ℤ) (t : ℝ) : bump n t ≤ 1 := by
  rw [bump]
  split_ifs
  exacts [profile_le_one _, zero_le_one]

/-- Where `bump n` is not zero, `0 < t < 1` and `n - 1 < lam t < n + 1`. -/
private theorem lt_of_bump_ne_zero {n : ℤ} {t : ℝ} (h : bump n t ≠ 0) :
    t ∈ Ioo (0 : ℝ) 1 ∧ (n : ℝ) - 1 < lam t ∧ lam t < n + 1 := by
  have ht : t ∈ Ioo (0 : ℝ) 1 := by_contra fun ht ↦ h (bump_eq_zero ht)
  rw [bump_of_mem n ht] at h
  obtain ⟨h1, h2⟩ := lt_of_profile_ne_zero h
  exact ⟨ht, by linarith, by linarith⟩

/-- A function that is not zero only where `0 < t < 1` and `c < lam t < d` vanishes outside a
compact interval `[a, b]` with `0 < a < b < 1`. -/
private theorem exists_Icc_of_lam {f : ℝ → ℝ} {c d : ℝ} (hcd : c < d)
    (h : ∀ t, f t ≠ 0 → t ∈ Ioo (0 : ℝ) 1 ∧ c < lam t ∧ lam t < d) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ b < 1 ∧ ∀ t, t ∉ Icc a b → f t = 0 := by
  refine ⟨sig c, sig d, sig_pos c, sig_lt_sig hcd, sig_lt_one d, fun t ht ↦ ?_⟩
  by_contra h0
  obtain ⟨h1, h2, h3⟩ := h t h0
  exact ht ⟨not_lt.1 fun h4 ↦ (h2.trans ((lam_lt_iff h1 c).2 h4)).false,
    ((lam_lt_iff h1 d).1 h3).le⟩

/-- A bump vanishes outside a compact interval inside the open interval `(0, 1)`: there are
`a` and `b` with `0 < a < b < 1` such that `bump n t = 0` for every `t` outside `[a, b]`.

Why it matters: the bump is zero near the times `0` and `1`; its compact support and its smoothness
on the whole line follow (`hasCompactSupport_bump`, `contDiff_bump`).

Proof idea: the bump is not zero only where `n - 1 < log (t / (1 - t)) < n + 1`, that is for `t`
between `sig (n - 1)` and `sig (n + 1)`, where `sig s = exp s / (1 + exp s)` is the inverse of the
time change. -/
theorem exists_Icc_bump (n : ℤ) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ b < 1 ∧ ∀ t, t ∉ Icc a b → bump n t = 0 :=
  exists_Icc_of_lam (by linarith) fun _ h ↦ lt_of_bump_ne_zero h

/-- A bump has compact support.

Why it matters: with `contDiff_bump` it puts the bumps into the class `BoundedSmooth` of
`Average.lean`; `Companion.lean` and `UniformAnalytic.lean` use it this way.

Proof idea: the bump vanishes outside the compact interval of `exists_Icc_bump`. -/
theorem hasCompactSupport_bump (n : ℤ) : HasCompactSupport (bump n) := by
  obtain ⟨a, b, -, -, -, h⟩ := exists_Icc_bump n
  exact HasCompactSupport.intro isCompact_Icc h

/-- A bump is smooth on the whole line.

Why it matters: the bump is smooth also at the times `0` and `1`, where the formula with the
logarithm ends.

Proof idea: at a time inside `(0, 1)` the bump is a composition of smooth maps. Near a time outside
`(0, 1)` it is zero, by `exists_Icc_bump`. -/
theorem contDiff_bump (n : ℤ) : ContDiff ℝ ∞ (bump n) := by
  refine contDiff_iff_contDiffAt.2 fun t ↦ ?_
  by_cases ht : t ∈ Ioo (0 : ℝ) 1
  -- inside `(0, 1)`: a composition of smooth maps, equal to the bump near `t`
  · have h1 : ContDiffAt ℝ ∞ (fun t ↦ profile (lam t - n)) t :=
      contDiff_profile.contDiffAt.comp t ((contDiffAt_lam ht).sub contDiffAt_const)
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds ht] with t' ht' using bump_of_mem n ht'
  -- outside `(0, 1)`: the bump vanishes near `t`
  · obtain ⟨a, b, ha, -, hb, h⟩ := exists_Icc_bump n
    have hmem : (Icc a b)ᶜ ∈ 𝓝 t :=
      isClosed_Icc.isOpen_compl.mem_nhds fun h' ↦ ht ⟨ha.trans_le h'.1, h'.2.trans_lt hb⟩
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hmem] with t' ht' using h t' ht'

/-! ### The sum of the bumps -/

/-- Where `bump n` is not zero, `n` is `⌊lam t⌋` or `⌊lam t⌋ + 1`. -/
private theorem floor_of_bump_ne_zero {n : ℤ} {t : ℝ} (h : bump n t ≠ 0) :
    n = ⌊lam t⌋ ∨ n = ⌊lam t⌋ + 1 := by
  obtain ⟨-, h1, h2⟩ := lt_of_bump_ne_zero h
  have h3 : n - 1 ≤ ⌊lam t⌋ := Int.le_floor.2 (by push_cast; exact h1.le)
  have h4 : ⌊lam t⌋ < n + 1 := Int.floor_lt.2 (by push_cast; exact h2)
  omega

/-- At every time `t` with `0 < t < 1`, the family of the values `bump n t`, `n : ℤ`, is
summable with sum one.

Why it matters: this is the partition of unity; `wide_eq_one` and `exists_finset_bump` rest on it.

Proof idea: let `s = log (t / (1 - t))` and let `u` be the fractional part of `s`. Only the bumps
number `⌊s⌋` and `⌊s⌋ + 1` can be different from zero at `t`. Their values are `ψ u` and
`ψ (u - 1)`, and `ψ u + ψ (u - 1) = S (u + 1) - S (u - 1) = 1`. -/
theorem hasSum_bump {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : HasSum (fun n : ℤ ↦ bump n t) 1 := by
  -- the bumps number `⌊lam t⌋` and `⌊lam t⌋ + 1` have the values `ψ u` and `ψ (u - 1)`,
  -- with `u` the fractional part of `lam t`; they sum to one
  have h1 : ∑ n ∈ ({⌊lam t⌋, ⌊lam t⌋ + 1} : Finset ℤ), bump n t = 1 := by
    rw [Finset.sum_pair (by omega), bump_of_mem _ ht, bump_of_mem _ ht, Int.cast_add,
      Int.cast_one, ← sub_sub]
    exact profile_add_profile (Int.fract_nonneg (lam t)) (Int.fract_lt_one (lam t)).le
  -- all other bumps vanish at `t`, so the sum over the integers is this finite sum
  rw [← h1]
  exact hasSum_sum_of_ne_finset_zero fun n hn ↦ by_contra fun h ↦ hn (by
    rw [Finset.mem_insert, Finset.mem_singleton]
    exact floor_of_bump_ne_zero h)

/-- At every time `t` with `0 < t < 1`, the sum of the values `bump n t` over `n : ℤ` is one.

Why it matters: it is `hasSum_bump` in the form with the infinite sum, used for
`exists_bump_ne_zero`.

Proof idea: the sum of a summable family is its `tsum`. -/
theorem tsum_bump {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : ∑' n : ℤ, bump n t = 1 :=
  (hasSum_bump ht).tsum_eq

/-- Where `bump n` is not zero, every bump other than `bump (n - 1)`, `bump n` and
`bump (n + 1)` vanishes. -/
private theorem bump_eq_zero_of_notMem {n m : ℤ} {t : ℝ} (h : bump n t ≠ 0)
    (hm : m ∉ Finset.Icc (n - 1) (n + 1)) : bump m t = 0 := by
  by_contra h0
  have h1 := floor_of_bump_ne_zero h
  have h2 := floor_of_bump_ne_zero h0
  exact hm (Finset.mem_Icc.2 (by omega))

/-- At every time `t` with `0 < t < 1` some bump is not zero.

Why it matters: every time of `(0, 1)` lies in a slab; `Companion.lean` uses it to choose a slab at
a given time (`smallAtEnds_tsum_piece`).

Proof idea: if all bumps vanished at `t`, their sum would be zero and not one (`tsum_bump`). -/
theorem exists_bump_ne_zero {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : ∃ n, bump n t ≠ 0 := by
  by_contra! h
  simpa [h] using tsum_bump ht

/-- Near a time at which `bump n` is not zero, every bump other than `bump (n - 1)`, `bump n`
and `bump (n + 1)` vanishes.

Why it matters: near such a time a sum over all bumps is a sum of three terms; `Companion.lean`
uses it for the sum of the corrections.

Proof idea: `bump n` is continuous, so it is not zero near `t`. At a time where two bumps are not
zero, their indices are `⌊s⌋` or `⌊s⌋ + 1` with `s = log (t / (1 - t))`, so they differ by
at most one. -/
theorem eventually_bump_eq_zero {n : ℤ} {t : ℝ} (h : bump n t ≠ 0) :
    ∀ᶠ t' in 𝓝 t, ∀ m ∉ Finset.Icc (n - 1) (n + 1), bump m t' = 0 := by
  filter_upwards [(contDiff_bump n).continuous.continuousAt.eventually_ne h] with t' ht'
  exact fun m hm ↦ bump_eq_zero_of_notMem ht' hm

/-- **The bumps with small index stay away from the ends.** For every `j` there are
`0 < a < b < 1` such that a bump that is not zero at a time outside `[a, b]` has an index `n`
with `j ≤ |n|`.

Why it matters: near the ends of the time interval only the bumps with large `|n|` are not zero, so
a condition on the slabs with `j ≤ |n|` is a condition near the ends; `Companion.lean` uses it
this way (`smallAtEnds_tsum_piece`).

Proof idea: a bump with `|n| < j` is not zero only where `-j - 1 < log (t / (1 - t)) < j + 1`, that
is for `t` between `sig (-j - 1)` and `sig (j + 1)`, where `sig s = exp s / (1 + exp s)` is the
inverse of the time change. -/
theorem exists_Icc_natAbs_le (j : ℕ) : ∃ a b : ℝ, 0 < a ∧ a < b ∧ b < 1 ∧
    ∀ t, t ∉ Icc a b → ∀ n : ℤ, bump n t ≠ 0 → j ≤ n.natAbs := by
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  refine ⟨sig (-(j : ℝ) - 1), sig ((j : ℝ) + 1), sig_pos _, sig_lt_sig (by linarith),
    sig_lt_one _, fun t ht n hn ↦ ?_⟩
  -- if `|n| < j`, then `-j - 1 < lam t < j + 1`, so `t` is between `sig (-j - 1)` and
  -- `sig (j + 1)`
  obtain ⟨hI, h1, h2⟩ := lt_of_bump_ne_zero hn
  by_contra hlt
  have h3 : -(j : ℤ) < n ∧ n < j := by omega
  have h4 : -(j : ℝ) < n := by exact_mod_cast h3.1
  have h5 : (n : ℝ) < j := by exact_mod_cast h3.2
  exact ht ⟨not_lt.1 fun h6 ↦ by linarith [(lam_lt_iff hI (-(j : ℝ) - 1)).2 h6],
    ((lam_lt_iff hI ((j : ℝ) + 1)).1 (by linarith)).le⟩

/-! ### The wide bumps -/

/-- The wide bump number `n`: the sum of the bumps `bump m` over the integers `m` with
`n - 1 ≤ m ≤ n + 1`, that is of `bump (n - 1)`, `bump n` and `bump (n + 1)`. It is equal to
one where `bump n` is not zero (`wide_eq_one`). -/
def wide (n : ℤ) (t : ℝ) : ℝ :=
  ∑ m ∈ Finset.Icc (n - 1) (n + 1), bump m t

/-- A wide bump is smooth on the whole line.

Why it matters: `wide n` is a cutoff in time; `Companion.lean` multiplies fields with it and needs
the product to be smooth (`SlabField.contDiff_cut_wide`).

Proof idea: a finite sum of smooth functions. -/
theorem contDiff_wide (n : ℤ) : ContDiff ℝ ∞ (wide n) :=
  ContDiff.sum fun m _ ↦ contDiff_bump m

/-- A wide bump vanishes outside the open interval `(0, 1)`.

Why it matters: a field times `wide n` vanishes at the times outside `(0, 1)`; `Companion.lean`
uses it.

Proof idea: each of the three bumps vanishes there (`bump_eq_zero`). -/
theorem wide_eq_zero {n : ℤ} {t : ℝ} (ht : t ∉ Ioo (0 : ℝ) 1) : wide n t = 0 :=
  Finset.sum_eq_zero fun _ _ ↦ bump_eq_zero ht

/-- The wide bump number `n` is equal to one where the bump number `n` is not zero.

Why it matters: where `bump n` is not zero, a field times `wide n` is the field itself;
`Companion.lean` and `Analytic.lean` use it this way.

Proof idea: where `bump n` is not zero, all bumps other than the three of `wide n` vanish, so the
three sum to one by `hasSum_bump`. -/
theorem wide_eq_one {n : ℤ} {t : ℝ} (h : bump n t ≠ 0) : wide n t = 1 :=
  (hasSum_sum_of_ne_finset_zero fun _ hm ↦ bump_eq_zero_of_notMem h hm).unique
    (hasSum_bump (lt_of_bump_ne_zero h).1)

/-- Where `bump n₀` is not zero, the wide bumps `wide n` with `n₀ - 1 ≤ n ≤ n₀ + 1` are
positive.

Why it matters: a hypothesis at the times where `wide n` is not zero applies to the three indices
`n` near a slab `n₀`; `Companion.lean` uses it this way (`smallAtEnds_tsum_piece`).

Proof idea: `bump n₀` is one of the three nonnegative terms of `wide n`, and it is positive. -/
theorem wide_pos {n₀ n : ℤ} {t : ℝ} (h : bump n₀ t ≠ 0)
    (hn : n ∈ Finset.Icc (n₀ - 1) (n₀ + 1)) : 0 < wide n t := by
  have hmem : n₀ ∈ Finset.Icc (n - 1) (n + 1) := by
    rw [Finset.mem_Icc] at hn ⊢
    omega
  exact (lt_of_le_of_ne (bump_nonneg n₀ t) (Ne.symm h)).trans_le
    (Finset.single_le_sum (f := fun m ↦ bump m t) (fun m _ ↦ bump_nonneg m t) hmem)

/-- A wide bump vanishes outside a compact interval inside the open interval `(0, 1)`: there
are `a` and `b` with `0 < a < b < 1` such that `wide n t = 0` for every `t` outside `[a, b]`.

Why it matters: `Companion.lean` uses the interval to show that a field of its class `SlabField`
times `wide n` is smooth with compact support (`SlabField.contDiff_cut_wide`,
`SlabField.hasCompactSupport_cut_wide`).

Proof idea: a wide bump is not zero only where `n - 2 < log (t / (1 - t)) < n + 2`, because one of
its three bumps is not zero there. -/
theorem exists_Icc_wide (n : ℤ) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ b < 1 ∧ ∀ t, t ∉ Icc a b → wide n t = 0 := by
  refine exists_Icc_of_lam (c := n - 2) (d := n + 2) (by linarith) fun t h ↦ ?_
  obtain ⟨m, hm, h0⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨ht, h1, h2⟩ := lt_of_bump_ne_zero h0
  rw [Finset.mem_Icc] at hm
  have h3 : (n : ℝ) - 1 ≤ m := by exact_mod_cast hm.1
  have h4 : (m : ℝ) ≤ n + 1 := by exact_mod_cast hm.2
  exact ⟨ht, by linarith, by linarith⟩

/-! ### Local finiteness -/

/-- Local finiteness in a strong form. For every time `t` with `0 < t < 1` there is a finite
set `s` of indices such that, for every `t'` near `t`, the bumps with index outside `s` vanish
at `t'` and the bumps with index in `s` sum to one at `t'`.

Why it matters: near every time of `(0, 1)` a sum with the factors `bump n` is a finite sum over
one fixed set of indices; `Analytic.lean` uses it for the companion fields
(`eventually_add_tsum_piece`).

Proof idea: take `n` with `bump n t ≠ 0` and the set of the indices `n - 1`, `n`, `n + 1`. Near
`t` the bump `n` is still not zero; there the other bumps vanish and the three sum to one
(`wide_eq_one`). -/
theorem exists_finset_bump {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ∃ s : Finset ℤ, ∀ᶠ t' in 𝓝 t, (∀ n ∉ s, bump n t' = 0) ∧ ∑ n ∈ s, bump n t' = 1 := by
  obtain ⟨n, hn⟩ := exists_bump_ne_zero ht
  refine ⟨Finset.Icc (n - 1) (n + 1), ?_⟩
  filter_upwards [(contDiff_bump n).continuous.continuousAt.eventually_ne hn] with t' ht'
  exact ⟨fun m hm ↦ bump_eq_zero_of_notMem ht' hm, wide_eq_one ht'⟩

end NavierStokes.AnalyticForce
