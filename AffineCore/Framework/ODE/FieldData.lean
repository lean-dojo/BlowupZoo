/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Framework.ODE.Solution
public import AffineCore.Framework.ODE.Flow
import AffineCore.Framework.ODE.Bootstrap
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
import Mathlib.Tactic.Monotonicity.Lemmas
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
# Smooth fields give the data of the bootstrap

A time-dependent field that is `C^1` on an open set of `ℝ × E` (with `E` finite dimensional) is
locally Lipschitz, so it has unique solutions and, around any compact set, a uniform Lipschitz
constant, a bound and a thickening (`field_data`). Feeding this into the bootstrap of
`AffineCore.Framework.ODE.Bootstrap` gives `closed_open_of_contDiffOn`.

`closed_open_of_contDiffOn` is the bootstrap the stage schema runs once for each of growth, blend
and steer (book chapter 18, "The stage schema"): if every solution in the assumed bands recovers the
strictly narrower bands and a compact set, the flow from `x0` exists on all of `[t0, t1]` and stays
there.
-/

public section

noncomputable section

open Set Filter Topology Metric

namespace AffineCore
namespace ODE

/-- A `C^1` map on an open set of `ℝ × E` is locally Lipschitz on every subset of that open set. -/
private theorem locallyLipschitzOn_of_contDiffOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {O A : Set (ℝ × E)} (hO : IsOpen O) (hAO : A ⊆ O)
    {F : ℝ × E → E} (hF : ContDiffOn ℝ 1 F O) : LocallyLipschitzOn A F := by
  intro p hp
  have hat : ContDiffAt ℝ 1 F p := hF.contDiffAt (hO.mem_nhds (hAO hp))
  obtain ⟨K, t, ht, hK⟩ := hat.exists_lipschitzOnWith
  exact ⟨K, t, mem_nhdsWithin_of_mem_nhds ht, hK⟩

/-- A Lipschitz bound on a product `T ×ˢ S` restricts to the same bound on each time slice
`{t} × S`. -/
private theorem lipschitzOnWith_slice {E : Type*} [NormedAddCommGroup E] {K : NNReal}
    {F : ℝ × E → E} {T : Set ℝ} {S : Set E}
    (h : LipschitzOnWith K F (T ×ˢ S)) {t : ℝ} (ht : t ∈ T) :
    LipschitzOnWith K (fun z ↦ F (t, z)) S := by
  intro x hx y hy
  have := h (x := (t, x)) (y := (t, y)) ⟨ht, hx⟩ ⟨ht, hy⟩
  refine this.trans (le_of_eq ?_)
  simp [Prod.edist_eq]

section Data

/-- Uniform data around a compact set: for a `C^1` field on an open `O ⊇ [t0, t1] ×ˢ U` and a
compact `C ⊆ U`, there are a radius `R > 0` and a compact `S ⊆ U` containing every closed ball of
radius `R` about `C`, on which the field is uniformly Lipschitz, continuous in time and bounded. -/
theorem field_data {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {v : ℝ → E → E} {O : Set (ℝ × E)} {U C : Set E} {t0 t1 : ℝ}
    (hO : IsOpen O) (hv : ContDiffOn ℝ 1 (fun p : ℝ × E ↦ v p.1 p.2) O)
    (hU : IsOpen U) (hC : IsCompact C) (hCU : C ⊆ U) (hUO : Icc t0 t1 ×ˢ U ⊆ O) :
    ∃ R : ℝ, 0 < R ∧ ∃ S : Set E, IsCompact S ∧ S ⊆ U ∧ (∀ x ∈ C, closedBall x R ⊆ S) ∧
      ∃ K L : NNReal, (∀ t ∈ Icc t0 t1, LipschitzOnWith K (v t) S) ∧
        (∀ x ∈ S, ContinuousOn (fun t ↦ v t x) (Icc t0 t1)) ∧
        (∀ t ∈ Icc t0 t1, ∀ x ∈ S, ‖v t x‖ ≤ L) := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  obtain ⟨R, hR, hRU⟩ := hC.exists_cthickening_subset_open hU hCU
  set S : Set E := cthickening R C
  have hSc : IsCompact S := hC.cthickening
  have hSU : S ⊆ U := hRU
  have hball : ∀ x ∈ C, closedBall x R ⊆ S := fun x hx ↦ closedBall_subset_cthickening hx R
  have hprod : IsCompact (Icc t0 t1 ×ˢ S) := isCompact_Icc.prod hSc
  have hsub : Icc t0 t1 ×ˢ S ⊆ O := (Set.prod_mono le_rfl hSU).trans hUO
  obtain ⟨K, hK⟩ :=
    (locallyLipschitzOn_of_contDiffOn hO hsub hv).exists_lipschitzOnWith_of_compact hprod
  have hcont : ContinuousOn (fun p : ℝ × E ↦ v p.1 p.2) (Icc t0 t1 ×ˢ S) :=
    hv.continuousOn.mono hsub
  obtain ⟨L0, hL0⟩ := hprod.exists_bound_of_continuousOn hcont
  refine ⟨R, hR, S, hSc, hSU, hball, K, ⟨max L0 0, le_max_right _ _⟩, ?_, ?_, ?_⟩
  · intro t ht
    exact lipschitzOnWith_slice hK ht
  · intro x hx
    have hmaps : MapsTo (fun t : ℝ ↦ (t, x)) (Icc t0 t1) (Icc t0 t1 ×ˢ S) := fun t ht ↦ ⟨ht, hx⟩
    exact hcont.comp (continuousOn_id.prodMk continuousOn_const) hmaps
  · intro t ht x hx
    have := hL0 (t, x) ⟨ht, hx⟩
    exact this.trans (le_max_left _ _)

/-- A `C^1` field on an open `O ⊇ [t0, t1] ×ˢ U` is locally Lipschitz on `U` in the sense of
`LocLipschitzOn`, uniformly for `t ∈ [t0, t1]`. -/
private theorem locLipschitzOn_of_contDiffOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {v : ℝ → E → E} {O : Set (ℝ × E)} {U : Set E} {t0 t1 : ℝ}
    (hO : IsOpen O) (hv : ContDiffOn ℝ 1 (fun p : ℝ × E ↦ v p.1 p.2) O)
    (hU : IsOpen U) (hUO : Icc t0 t1 ×ˢ U ⊆ O) : LocLipschitzOn v U t0 t1 := by
  intro p hp
  obtain ⟨R, hR, S, _, hSU, hball, K, L, hlip, _, _⟩ :=
    field_data hO hv hU isCompact_singleton (singleton_subset_iff.2 hp) hUO
  refine ⟨K, R, hR, (ball_subset_closedBall.trans (hball p rfl)).trans hSU, fun t ht ↦ ?_⟩
  exact (hlip t ht).mono (ball_subset_closedBall.trans (hball p rfl))

/-- A `C^1` field on an open `O ⊇ [t0, t1] ×ˢ U` has unique solutions in `U` from `t0`. -/
theorem uniqueSolutions_of_contDiffOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {v : ℝ → E → E} {O : Set (ℝ × E)} {U : Set E} {t0 t1 : ℝ}
    (hO : IsOpen O) (hv : ContDiffOn ℝ 1 (fun p : ℝ × E ↦ v p.1 p.2) O)
    (hU : IsOpen U) (hUO : Icc t0 t1 ×ˢ U ⊆ O) : UniqueSolutions v U t0 t1 :=
  uniqueSolutions_of_locLipschitzOn (locLipschitzOn_of_contDiffOn hO hv hU hUO)

/-- Bootstrap for smooth fields. Let the field be `C^1` on an open `O ⊇ [t0, t1] ×ˢ U`, let `C ⊆ U`
be compact and let `x0 ∈ C` satisfy the recovered bounds `g i x0 ≤ bnd' i`. If every solution that
keeps the assumed bounds `g i ≤ bnd i` keeps the recovered ones and stays in `C`, then the equation
is solvable on `[t0, t1]` from `x0`, and `flow v U t0 x0` stays in `C` and in the recovered bands
there. -/
theorem closed_open_of_contDiffOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {ι : Type*} [Finite ι] {v : ℝ → E → E} {O : Set (ℝ × E)}
    {U C : Set E} {g : ι → E → ℝ} {bnd bnd' : ι → ℝ} {t0 t1 : ℝ} {x0 : E}
    (ht : t0 ≤ t1) (hO : IsOpen O) (hv : ContDiffOn ℝ 1 (fun p : ℝ × E ↦ v p.1 p.2) O)
    (hU : IsOpen U) (hC : IsCompact C) (hCU : C ⊆ U) (hUO : Icc t0 t1 ×ˢ U ⊆ O)
    (hg : ∀ i, ContinuousOn (g i) U) (hlt : ∀ i, bnd' i < bnd i)
    (hx0 : x0 ∈ C) (hg0 : ∀ i, g i x0 ≤ bnd' i)
    (recover : ∀ c ∈ Icc t0 t1, ∀ x : ℝ → E, SolvesOn v U t0 c x → x t0 = x0 →
      (∀ t ∈ Icc t0 c, ∀ i, g i (x t) ≤ bnd i) → ∀ t ∈ Icc t0 c, x t ∈ C ∧
      ∀ i, g i (x t) ≤ bnd' i) :
    Solvable v U t0 x0 t1 ∧
      ∀ t ∈ Icc t0 t1, flow v U t0 x0 t ∈ C ∧ ∀ i, g i (flow v U t0 x0 t) ≤ bnd' i := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  obtain ⟨R, hR, S, _, _, hball, K, L, hlip, hcont, hbdd⟩ := field_data hO hv hU hC hCU hUO
  obtain ⟨x, hx, hx0, hstrong⟩ :=
    closed_open ht hU hC.isClosed hCU hg hlt hR hball hlip hcont hbdd hx0 hg0 recover
  have hsol : Solvable v U t0 x0 t1 := ⟨ht, x, hx, hx0⟩
  have huniq := uniqueSolutions_of_contDiffOn hO hv hU hUO
  have heq := flow_eqOn huniq hx hx0
  exact ⟨hsol, fun t htt ↦ by rw [heq htt]; exact hstrong t htt⟩

end Data

end ODE
end AffineCore
