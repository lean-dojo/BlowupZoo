/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import NavierStokes.AnalyticForce.Companion
import NavierStokes.Comparator.Bridge.Paper
import Questions.NavierStokes

/-!
# The companion force is in the force class of the Clay statement

## Motivation

Is the force of the companion flow, which need not have compact support in space, in the class
of the forces of the Clay statement (question `analytic`, Hou's third question, "Could this
blowup be built with a real-analytic force?", thought experiment `analytic-force`)? The
comparator statement of the library formalizes the class of the forces of the Navier-Stokes
problem on the whole space, condition (5) of Fefferman's statement, as
`NavierStokes.Comparator.ForceConditionDecay`. A force of this class is a function
`ℝⁿ → ℝ → ℝⁿ`, with the space variable first, that is smooth on `univ ×ˢ Ici 0` and such that
for every order `m` and every real exponent `K` there is a constant `C` with
`‖D^m f (x, t)‖ ≤ C / (1 + ‖x‖ + t) ^ K` for all `x` and all `t ≥ 0`, where `D^m` is the
derivative of order `m` within `univ ×ˢ Ici 0` in the two variables together. This file proves
that the companion force is in the class above.

## The idea

The force of the companion flow is the force of a flow of Theorem 1.1, which is smooth with
compact support, plus a correction. For admissible widths the correction is a decaying field
that vanishes at the times outside `(0, 1)`. It need not have compact support in space, so the
theorem of the library for forces with compact support does not apply to the companion force.
In Lean the companion force is `NavierStokes.AnalyticForce.force`, the correction is
`NavierStokes.AnalyticForce.forceCorr`, and the theorem of the library is
`NavierStokesR3.forceConditionDecay_of_compact`.

The class is closed under addition, the force of the flow of Theorem 1.1 is in the class by the
theorem of the library, and the correction is in the class for the following reason. After the
time `1` its derivatives vanish. Up to the time `1` the weight `(1 + ‖x‖ + t) ^ K` is at most a
constant times `(1 + ‖x‖) ^ N` for a natural number `N ≥ K`, and a decaying field has bounded
derivatives with every weight `(1 + ‖x‖) ^ N`.

## Main results

* **general lemma** `NavierStokes.AnalyticForce.forceConditionDecay_add`: the sum of two forces of
  the class is in the class, in every dimension.
* **general lemma** `NavierStokes.AnalyticForce.Decaying.forceConditionDecay`: a decaying field on
  space-time that vanishes at the times `t ≥ T`, for some `T`, is in the class after the change
  of the order of the variables (`NavierStokes.ComparatorBridge.toComparator`).
* **construction** `NavierStokes.AnalyticForce.forceConditionDecay_companion`: the companion
  force, for every flow with the properties of Theorem 1.1 at every real viscosity and all
  admissible widths, is in the class.

## Relations

* Uses, of this folder: `force`, `forceCorr`, `decaying_forceCorr`, `forceCorr_eq_zero`,
  `slabField_velocity` and `Admissible` of `NavierStokes.AnalyticForce.Companion`; `Decaying`
  and `decaying_iff` of `NavierStokes.AnalyticForce.Small`.
* Uses, of the older library: `NavierStokes.Comparator.ForceConditionDecay`;
  `NavierStokes.ComparatorBridge.toComparator`, `toComparator_smooth`, `toComparator_jet_norm`;
  `NavierStokesR3.forceConditionDecay_of_compact` of `NavierStokes.Comparator.Bridge.Paper`;
  `NavierStokesR3.ProblemStatement.CandidateProperties`.
* Relation to `NavierStokesR3.forceConditionDecay_of_compact`: that theorem is for a smooth
  force with compact support. `Decaying.forceConditionDecay` is for a decaying field that
  vanishes after a finite time, with no support condition in space. The proof of
  `forceConditionDecay_companion` uses both.
* The comparator statement (C) of the library
  (`NavierStokes.Comparator.navier_stokes_breakdown_R3`) has three parts: the condition on the
  initial velocity, the condition on the force, and that no global smooth solution of bounded
  energy exists. This file proves the condition on the force for the companion force.
* Used by `analyticCompanion` of `NavierStokes.AnalyticForce.Theorem`, for the property
  `force_decay` of `AnalyticBlowup`.

## What stays open

The statements of this file are on the force only. They do not say that no global smooth
solution of bounded energy exists for the companion force. That no global smooth solution of
uniformly bounded energy from rest exists for the companion force is
`NavierStokes.AnalyticForce.AnalyticCompanion.no_global_solution`, for `ν > 0`.

## References

* C. L. Fefferman, *Existence and smoothness of the Navier–Stokes equation*, Clay Mathematics
  Institute, [PDF](https://www.claymath.org/wp-content/uploads/2022/06/navierstokes.pdf).
  Condition (5), in the form of `NavierStokes.Comparator.ForceConditionDecay`.
-/

noncomputable section

open Set
open scoped ContDiff Topology

namespace NavierStokes.AnalyticForce

open NavierStokes.ProblemStatement (Space SpaceTime VelocityField PressureField futureDomain)
open NavierStokesR3.ProblemStatement (CandidateProperties)
open NavierStokes.Comparator (ForceConditionDecay)
open NavierStokes.ComparatorBridge (toComparator toComparator_smooth toComparator_jet_norm)

/-- **The force class of condition (5) is closed under addition.** If `f` and `g` satisfy
`NavierStokes.Comparator.ForceConditionDecay`, the form of condition (5) of Fefferman's statement
in the comparator statement of the library, then so does `fun x t ↦ f x t + g x t`. The dimension
`n` is arbitrary.

Why it matters: the companion force is the sum of a force with compact support and a decaying
correction, and the two summands are in the class by two different theorems.

Proof idea: the derivatives of the sum within `univ ×ˢ Ici 0` are the sums of the derivatives,
and the two bounds add, with the constant `C₁ + C₂`. -/
theorem forceConditionDecay_add {n : ℕ}
    {f g : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    (hf : ForceConditionDecay f) (hg : ForceConditionDecay g) :
    ForceConditionDecay fun x t ↦ f x t + g x t := by
  have hs : UniqueDiffOn ℝ ((univ : Set (EuclideanSpace ℝ (Fin n))) ×ˢ Ici (0 : ℝ)) :=
    uniqueDiffOn_univ.prod (uniqueDiffOn_Ici 0)
  refine ⟨⟨hf.smooth.add hg.smooth⟩, fun m K ↦ ?_⟩
  obtain ⟨C₁, h₁⟩ := hf.decay m K
  obtain ⟨C₂, h₂⟩ := hg.decay m K
  refine ⟨C₁ + C₂, fun x t ht ↦ ?_⟩
  have hx : (x, t) ∈ (univ : Set (EuclideanSpace ℝ (Fin n))) ×ˢ Ici (0 : ℝ) := ⟨mem_univ _, ht⟩
  have hm : ((m : ℕ) : WithTop ℕ∞) ≤ ∞ := ENat.natCast_le_of_coe_top_le_withTop le_rfl m
  -- the derivative of the sum within `univ ×ˢ Ici 0` is the sum of the derivatives
  have hadd : iteratedFDerivWithin ℝ m (↿fun x t ↦ f x t + g x t) (univ ×ˢ Ici 0) (x, t) =
      iteratedFDerivWithin ℝ m (↿f) (univ ×ˢ Ici 0) (x, t) +
        iteratedFDerivWithin ℝ m (↿g) (univ ×ˢ Ici 0) (x, t) :=
    fun_iteratedFDerivWithin_add_apply ((hf.smooth (x, t) hx).of_le hm)
      ((hg.smooth (x, t) hx).of_le hm) hs hx
  rw [hadd, add_div]
  exact (norm_add_le _ _).trans (add_le_add (h₁ x t ht) (h₂ x t ht))

/-- The derivatives of a field that vanishes at the times `t ≥ T` vanish at the times `t > T`. -/
private theorem iteratedFDeriv_eq_zero_of_lt {g : VelocityField} {T : ℝ}
    (hT : ∀ z : SpaceTime, T ≤ z.1 → g z = 0) (m : ℕ) {z : SpaceTime} (hz : T < z.1) :
    iteratedFDeriv ℝ m g z = 0 := by
  have hU : {w : SpaceTime | T < w.1} ∈ 𝓝 z :=
    (isOpen_lt continuous_const continuous_fst).mem_nhds hz
  have he : g =ᶠ[𝓝 z] fun _ ↦ 0 := Filter.eventually_of_mem hU fun w hw ↦ hT w (le_of_lt hw)
  simpa using (he.iteratedFDeriv ℝ m).eq_of_nhds

/-- **A decaying field that vanishes after a finite time is in the force class of condition
(5).** Let `g` be a decaying field on space-time, with the time variable first: `g` is smooth
and for all `k` and `N` the weighted derivative `(1 + ‖x‖) ^ N * ‖D^k g (t, x)‖` is bounded. If
`g` vanishes at every point with time `t ≥ T`, for some real `T`, then `g` with the space
variable first satisfies `NavierStokes.Comparator.ForceConditionDecay`, the form of condition (5)
of Fefferman's statement in the comparator statement of the library: for every order `m` and
every real `K` the derivative of order `m` has norm at most `C / (1 + ‖x‖ + t) ^ K` for
`t ≥ 0`.

Why it matters: it gives condition (5) with no support condition in space; the correction
`forceCorr` of the companion force is such a field.

Proof idea: after the time `T` the derivatives vanish. Up to the time `T`,
`(1 + ‖x‖ + t) ^ K ≤ (1 + |T|) ^ N * (1 + ‖x‖) ^ N` for a natural number `N ≥ K`, and the bound of
the decaying field with the weight `(1 + ‖x‖) ^ N` gives the constant. -/
theorem Decaying.forceConditionDecay {g : VelocityField} (hg : Decaying g) {T : ℝ}
    (hT : ∀ z : SpaceTime, T ≤ z.1 → g z = 0) : ForceConditionDecay (toComparator g) := by
  obtain ⟨hsm, hbd⟩ := decaying_iff.1 hg
  refine ⟨⟨toComparator_smooth hsm.contDiffOn⟩, fun m K ↦ ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_ge K
  obtain ⟨C, hC⟩ := hbd m N
  have hC0 : 0 ≤ C := (mul_nonneg (by positivity) (norm_nonneg _)).trans (hC (0, 0))
  have hfut : UniqueDiffOn ℝ futureDomain := (uniqueDiffOn_Ici 0).prod uniqueDiffOn_univ
  refine ⟨(1 + |T|) ^ N * C, fun x t ht ↦ ?_⟩
  have hz : ((t, x) : SpaceTime) ∈ futureDomain := ⟨ht, mem_univ _⟩
  rw [toComparator_jet_norm g m x ht, iteratedFDerivWithin_eq_iteratedFDeriv hfut
    (hsm.contDiffAt.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl m)) hz]
  have hbase : 1 ≤ 1 + ‖x‖ + t := by linarith [norm_nonneg x]
  have hpos : 0 < (1 + ‖x‖ + t) ^ K := Real.rpow_pos_of_pos (by linarith) K
  rcases lt_or_ge T t with hlt | hle
  · -- after the time `T` the derivatives vanish
    rw [iteratedFDeriv_eq_zero_of_lt hT m (z := (t, x)) hlt, norm_zero]
    exact div_nonneg (mul_nonneg (by positivity) hC0) hpos.le
  · -- up to the time `T`: `(1 + ‖x‖ + t) ^ K ≤ (1 + |T|) ^ N * (1 + ‖x‖) ^ N`
    have h1 : (1 + ‖x‖ + t) ^ K ≤ (1 + ‖x‖ + t) ^ N := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hbase hN
    have h2 : (1 + ‖x‖ + t) ^ N ≤ (1 + |T|) ^ N * (1 + ‖x‖) ^ N := by
      rw [← mul_pow]
      refine pow_le_pow_left₀ (by linarith) ?_ N
      nlinarith [norm_nonneg x, abs_nonneg T, le_abs_self T,
        mul_nonneg (abs_nonneg T) (norm_nonneg x)]
    rw [le_div_iff₀ hpos]
    calc ‖iteratedFDeriv ℝ m g (t, x)‖ * (1 + ‖x‖ + t) ^ K
        ≤ ‖iteratedFDeriv ℝ m g (t, x)‖ * ((1 + |T|) ^ N * (1 + ‖x‖) ^ N) :=
          mul_le_mul_of_nonneg_left (h1.trans h2) (norm_nonneg _)
      _ = (1 + |T|) ^ N * ((1 + ‖x‖) ^ N * ‖iteratedFDeriv ℝ m g (t, x)‖) := by ring
      _ ≤ (1 + |T|) ^ N * C := mul_le_mul_of_nonneg_left (hC (t, x)) (by positivity)

/-- **The companion force is in the force class of the Clay statement.** For a flow
`(u, p, f, K)` with the properties of Theorem 1.1 at a viscosity `ν` and admissible widths `ρ`,
the companion force `force ν u p f ρ`, with the space variable first, satisfies
`NavierStokes.Comparator.ForceConditionDecay`, the form of condition (5) of Fefferman's statement
in the comparator statement of the library. This is a statement on the force only. It does not
say that no global smooth solution of bounded energy exists for the companion force.

Why it matters: the companion force is a force of the class of the Clay statement, although it
need not have compact support in space.

Proof idea: the companion force is the force `f` plus `forceCorr`; `f` is in the class by
`NavierStokesR3.forceConditionDecay_of_compact`, the correction by
`Decaying.forceConditionDecay` with `T = 1`, and the class is closed under addition. -/
@[answers analytic : construction]
theorem forceConditionDecay_companion {ν : ℝ} {u : VelocityField} {p : PressureField}
    {f : VelocityField} {K : Set Space} {ρ : ℤ → ℝ} (h : CandidateProperties ν u p f K)
    (hρ : Admissible u p ρ) : ForceConditionDecay (toComparator (force ν u p f ρ)) :=
  forceConditionDecay_add
    (NavierStokesR3.forceConditionDecay_of_compact h.force_smooth h.force_support.1)
    ((decaying_forceCorr hρ ν).forceConditionDecay (T := 1) fun _ hz ↦
      forceCorr_eq_zero (slabField_velocity h) hρ ν fun hmem ↦ absurd hmem.2 (not_lt.2 hz))

end NavierStokes.AnalyticForce
