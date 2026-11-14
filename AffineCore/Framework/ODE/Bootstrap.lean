/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Framework.ODE.Solution
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Data.NNRat.Floor
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Geometry.Euclidean.Volume.Basic
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.Height.Projectivization
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.Order.CompletePartialOrder
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Rational
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Topology.Sheaves.Init

/-!
# The bootstrap for solutions confined to boxes

The continuity argument behind every box of the stage skeleton. Finitely many continuous observables
`g i` are assumed to stay below `bnd i` and are recovered below the strictly smaller `bnd' i`,
together with membership in a closed set `C` inside the open domain `U`.

`bootstrap_apriori` shows that any solution starting at `x0` then obeys the recovered bounds on its
whole interval. `closed_open` adds a Lipschitz and bounded field on a thickening of `C` and
concludes that a solution exists on all of `[t0, t1]` and stays in the recovered box. The smooth
version for the stage fields is `closed_open_of_contDiffOn` in `AffineCore.Framework.ODE.FieldData`.
-/

public section

noncomputable section

open Set Filter Topology Metric

namespace AffineCore
namespace ODE

section Apriori

/-- A priori half of the bootstrap: if every solution that stays in the assumed bands `g i ≤ bnd i`
recovers the bands `g i ≤ bnd' i` and stays in `C`, then any `f` solving the equation on `[t0, c]`
from `x0` with `x0` in the recovered box stays in `C` and in the recovered bands up to `c`. The
proof is a real induction on `[t0, c]` that uses the strict gap `bnd' i < bnd i`. -/
private theorem bootstrap_apriori {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*}
    [Finite ι] {v : ℝ → E → E} {U : Set E} {C : Set E} {g : ι → E → ℝ} {bnd bnd' : ι → ℝ}
    {t0 t1 : ℝ} {x0 : E} (hU : IsOpen U) (hC : IsClosed C) (hCU : C ⊆ U)
    (hg : ∀ i, ContinuousOn (g i) U) (hlt : ∀ i, bnd' i < bnd i)
    (hx0 : x0 ∈ C) (hg0 : ∀ i, g i x0 ≤ bnd' i)
    (recover : ∀ c ∈ Icc t0 t1, ∀ x : ℝ → E, SolvesOn v U t0 c x → x t0 = x0 →
      (∀ t ∈ Icc t0 c, ∀ i, g i (x t) ≤ bnd i) → ∀ t ∈ Icc t0 c, x t ∈ C ∧ ∀ i, g i (x t) ≤ bnd' i)
    {c : ℝ} (hc : c ∈ Icc t0 t1) {f : ℝ → E} (hf0 : f t0 = x0) (hfc : ContinuousOn f (Icc t0 c))
    (hfd : ∀ t ∈ Ioo t0 c, HasDerivAt f (v t (f t)) t) :
    ∀ t ∈ Icc t0 c, f t ∈ C ∧ ∀ i, g i (f t) ≤ bnd' i := by
  refine induction_Icc hc.1 (fun s ↦ f s ∈ C ∧ ∀ i, g i (f s) ≤ bnd' i) ?_ ?_ ?_
  · rw [hf0]; exact ⟨hx0, hg0⟩
  · intro t ht hprev
    have htc : t ∈ Icc t0 c := ⟨ht.1.le, ht.2⟩
    have hcontt : ContinuousWithinAt f (Ico t0 t) t :=
      (hfc t htc).mono (Ico_subset_Icc_self.trans (Icc_subset_Icc le_rfl ht.2))
    have : (𝓝[Ico t0 t] t).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico ht.1.ne, ]
      exact ⟨ht.1.le, le_rfl⟩
    have hlimf : Tendsto f (𝓝[Ico t0 t] t) (𝓝 (f t)) := hcontt.tendsto
    have hmemC : f t ∈ C := by
      refine hC.mem_of_tendsto hlimf ?_
      exact eventually_nhdsWithin_of_forall (fun s hs ↦ (hprev s hs).1)
    refine ⟨hmemC, fun i ↦ ?_⟩
    have hgi : Tendsto (fun s ↦ g i (f s)) (𝓝[Ico t0 t] t) (𝓝 (g i (f t))) := by
      have h1 : ContinuousWithinAt (g i) U (f t) := hg i (f t) (hCU hmemC)
      have h2 : Tendsto f (𝓝[Ico t0 t] t) (𝓝[U] (f t)) :=
        tendsto_nhdsWithin_iff.2 ⟨hlimf, eventually_nhdsWithin_of_forall
          (fun s hs ↦ hCU (hprev s hs).1)⟩
      exact h1.tendsto.comp h2
    exact le_of_tendsto_of_tendsto hgi tendsto_const_nhds
      (eventually_nhdsWithin_of_forall (fun s hs ↦ (hprev s hs).2 i))
  · intro t ht hupto
    have htc : t ∈ Icc t0 c := ⟨ht.1, ht.2.le⟩
    have hft : f t ∈ C := (hupto t ⟨ht.1, le_rfl⟩).1
    have hcontt : ContinuousWithinAt f (Icc t0 c) t := hfc t htc
    have hevU : ∀ᶠ s in 𝓝[Icc t0 c] t, f s ∈ U :=
      hcontt.tendsto (hU.mem_nhds (hCU hft))
    have hevg : ∀ᶠ s in 𝓝[Icc t0 c] t, ∀ i, g i (f s) < bnd i := by
      rw [eventually_all]
      intro i
      have h1 : ContinuousWithinAt (g i) U (f t) := hg i (f t) (hCU hft)
      have h2 : Tendsto f (𝓝[Icc t0 c] t) (𝓝[U] (f t)) :=
        tendsto_nhdsWithin_iff.2 ⟨hcontt.tendsto, hevU⟩
      have h3 : Tendsto (fun s ↦ g i (f s)) (𝓝[Icc t0 c] t) (𝓝 (g i (f t))) := h1.tendsto.comp h2
      have hlt' : g i (f t) < bnd i := ((hupto t ⟨ht.1, le_rfl⟩).2 i).trans_lt (hlt i)
      exact h3.eventually (eventually_lt_nhds hlt')
    obtain ⟨ε, hε, hball⟩ : ∃ ε > 0, ∀ s ∈ Icc t0 c, dist s t < ε → f s ∈ U ∧
        ∀ i, g i (f s) < bnd i := by
      have := (hevU.and hevg)
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at this
      obtain ⟨ε, hε, h⟩ := this
      exact ⟨ε, hε, fun s hs hd ↦ h hd hs⟩
    refine ⟨ε / 2, half_pos hε, fun s hs hsc ↦ ?_⟩
    have weak : ∀ r ∈ Icc t0 s, f r ∈ U ∧ ∀ i, g i (f r) ≤ bnd i := by
      intro r hr
      rcases le_or_gt r t with hrt | hrt
      · have := hupto r ⟨hr.1, hrt⟩
        exact ⟨hCU this.1, fun i ↦ (this.2 i).trans (hlt i).le⟩
      · have hrc : r ∈ Icc t0 c := ⟨hr.1, hr.2.trans hsc⟩
        have hd : dist r t < ε := by
          rw [Real.dist_eq, abs_of_pos (sub_pos.2 hrt)]
          linarith [hr.2, hs.2]
        have := hball r hrc hd
        exact ⟨this.1, fun i ↦ (this.2 i).le⟩
    have hsol : SolvesOn v U t0 s f :=
      ⟨hfc.mono (Icc_subset_Icc le_rfl hsc), fun r hr ↦ hfd r ⟨hr.1, lt_of_lt_of_le hr.2 hsc⟩,
        fun r hr ↦ (weak r hr).1⟩
    exact recover s ⟨ht.1.trans hs.1.le, hsc.trans hc.2⟩ f hsol hf0 (fun r hr ↦ (weak r hr).2) s
      ⟨ht.1.trans hs.1.le, le_rfl⟩

/-- Closed-open bootstrap with existence. For a field that is `K`-Lipschitz, bounded by `L` and
continuous in time on a set `S` containing the `R`-thickening of the closed set `C ⊆ U`, the
recovery hypothesis gives a solution on all of `[t0, t1]` from `x0` that stays in `C` and in the
recovered bands. -/
theorem closed_open {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*} [Finite ι]
    {v : ℝ → E → E} {U : Set E} {C : Set E} {g : ι → E → ℝ} {bnd bnd' : ι → ℝ} {t0 t1 : ℝ} {x0 : E}
    [CompleteSpace E] {S : Set E} {K L : NNReal} {R : ℝ}
    (ht : t0 ≤ t1) (hU : IsOpen U) (hC : IsClosed C) (hCU : C ⊆ U)
    (hg : ∀ i, ContinuousOn (g i) U) (hlt : ∀ i, bnd' i < bnd i)
    (hR : 0 < R) (hthick : ∀ x ∈ C, closedBall x R ⊆ S)
    (hlip : ∀ t ∈ Icc t0 t1, LipschitzOnWith K (v t) S)
    (hcont : ∀ x ∈ S, ContinuousOn (fun t ↦ v t x) (Icc t0 t1))
    (hbdd : ∀ t ∈ Icc t0 t1, ∀ x ∈ S, ‖v t x‖ ≤ L)
    (hx0 : x0 ∈ C) (hg0 : ∀ i, g i x0 ≤ bnd' i)
    (recover : ∀ c ∈ Icc t0 t1, ∀ x : ℝ → E, SolvesOn v U t0 c x → x t0 = x0 →
      (∀ t ∈ Icc t0 c, ∀ i, g i (x t) ≤ bnd i) → ∀ t ∈ Icc t0 c, x t ∈ C ∧
      ∀ i, g i (x t) ≤ bnd' i) :
    ∃ x : ℝ → E, SolvesOn v U t0 t1 x ∧ x t0 = x0 ∧ ∀ t ∈ Icc t0 t1, x t ∈ C ∧
    ∀ i, g i (x t) ≤ bnd' i := by
  have hap : ∀ c ∈ Icc t0 t1, ∀ f : ℝ → E, f t0 = x0 → ContinuousOn f (Icc t0 c) →
      (∀ t ∈ Ioo t0 c, HasDerivAt f (v t (f t)) t) → ∀ t ∈ Icc t0 c, f t ∈ C :=
    fun c hc f hf0 hfc hfd t htc ↦
      (bootstrap_apriori hU hC hCU hg hlt hx0 hg0 recover hc hf0 hfc hfd t htc).1
  obtain ⟨f, hf0, hfc, hfd, hfC⟩ :=
    BoussinesqBlowup.Kit.ode_exists_global ht hR hthick hlip hcont hbdd hap
  have hstrong := bootstrap_apriori hU hC hCU hg hlt hx0 hg0 recover ⟨ht, le_rfl⟩ hf0 hfc hfd
  exact ⟨f, ⟨hfc, hfd, fun t htt ↦ hCU (hfC t htt)⟩, hf0, hstrong⟩

end Apriori

end ODE
end AffineCore
