/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Order.IsLUB

/-!
# Exhausting a bounded open interval by shorter ones

## Motivation

A solution of an evolution equation on `[0, T)` is often controlled on each `[0, T']` with
`T' < T` only: the classes `L^∞_loc([0, T); L²)` and `Lˢ_loc([0, T); L^q)` of a Leray–Hopf
solution are of this kind. Does a statement that holds at almost every time of each `(0, T')`
hold at almost every time of `(0, T)`?

## The idea

Yes. The interval `(a, b)` is the union of the intervals `(a, τₙ)` for a sequence `τₙ < b`
that tends to `b`, and a countable union of null sets is a null set.

## Main results

* `MeasureTheory.ae_restrict_Ioo_of_forall_Ioo` (**all** measures on `ℝ`, all `a`, `b`, all
  properties): a property that holds almost everywhere on `(a, c)` for every `c ∈ (a, b)` holds
  almost everywhere on `(a, b)`.

## Relations

PDEAtlas's `MeasureTheory.ae_restrict_Ioi_of_forall_Ioo` is the same statement for the
half-line `(a, ∞)`. Used by `NavierStokes.Nonuniqueness.Exact.ae_ae_eq_of_isProdiSerrin` and
`energyEquality_of_isProdiSerrin`.

## What stays open

The two statements are not derived from one statement for an interval with an endpoint in
the extended reals.
-/

@[expose] public section

open Set Filter Topology

namespace MeasureTheory

set_option linter.missingDocs true

/-- **Almost everywhere on every shorter interval gives almost everywhere on the interval.**
If a property holds almost everywhere on `(a, c)` for every `c ∈ (a, b)`, then it holds almost
everywhere on `(a, b)`. No uncountable intersection of exceptional sets is used: `(a, b)` is a
countable union of intervals `(a, τₙ)` with `τₙ < b`. -/
theorem ae_restrict_Ioo_of_forall_Ioo {μ : Measure ℝ} {a b : ℝ} {p : ℝ → Prop}
    (h : ∀ c ∈ Ioo a b, ∀ᵐ t ∂μ.restrict (Ioo a c), p t) :
    ∀ᵐ t ∂μ.restrict (Ioo a b), p t := by
  rcases le_or_gt b a with hba | hab
  · rw [Ioo_eq_empty (not_lt.mpr hba), Measure.restrict_empty]
    exact ae_zero ▸ Filter.eventually_bot
  · obtain ⟨τ, -, hτ, hτb⟩ := exists_seq_strictMono_tendsto' hab
    have hU : (⋃ n, Ioo a (τ n)) = Ioo a b := by
      ext r
      simp only [mem_iUnion, mem_Ioo]
      refine ⟨fun ⟨n, hn⟩ ↦ ⟨hn.1, hn.2.trans (hτ n).2⟩, fun hr ↦ ?_⟩
      obtain ⟨n, hn⟩ := (hτb.eventually (lt_mem_nhds hr.2)).exists
      exact ⟨n, hr.1, hn⟩
    rw [← hU, ae_restrict_iUnion_iff]
    exact fun n ↦ h (τ n) (hτ n)

end MeasureTheory
