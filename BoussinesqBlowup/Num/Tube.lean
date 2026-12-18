/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import Mathlib.Topology.Algebra.Module.ModuleTopology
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
import Mathlib.LinearAlgebra.AffineSpace.Ordered
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.Height.Projectivization
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.NumberTheory.SelbergSieve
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
# The tube invariant

The declarations of this module that the libraries `AffineCore` and `EulerBlowup` use:

* `tube_invariant_piece`: The tube invariant.
* `mv_enclosure_slope_aux`: Mean value theorem on an interval: for `g` with derivative `g'` on `[α,
  β]` and two points `p`, `u` there, `g u = g p + g' c * (u - p)` for some `c ∈ [α, β]`.
-/

public section

open Set Filter Topology

namespace BoussinesqBlowup.Num

/-- A function with positive derivative at `t` is larger than `f t` at every point just to the right
of `t`. -/
private theorem tube_invariant_piece_deriv_aux {f : ℝ → ℝ} {f' t : ℝ} (hf : HasDerivAt f f' t)
    (hpos : 0 < f') : ∀ᶠ s in 𝓝[>] t, f t < f s := by
  have h1 : Tendsto (slope f t) (𝓝[>] t) (𝓝 f') :=
    hf.tendsto_slope.mono_left (nhdsGT_le_nhdsNE t)
  filter_upwards [h1.eventually_const_lt hpos, self_mem_nhdsWithin] with s hs (hts : t < s)
  exact (slope_pos_iff hts).1 hs

/-- The tube invariant. Let `x` be continuous on `[a, b]` with derivative `v` on `(a, b)`, and let
the walls `lo`, `hi` be differentiable on `[a, b]`. If `x` starts strictly inside the walls, and
whenever `x` is in the closed tube and a component sits on a wall it moves strictly inward
(`v < hi'` on the upper wall, `lo' < v` on the lower), then `lo ≤ x ≤ hi` on all of `[a, b]`. The
proof takes the last time up to which `x` stays inside and derives a contradiction there. -/
theorem tube_invariant_piece {n : ℕ} {x v lo hi lo' hi' : Fin n → ℝ → ℝ} {a b : ℝ}
    (hxc : ∀ i, ContinuousOn (x i) (Icc a b))
    (hxd : ∀ i, ∀ s ∈ Ioo a b, HasDerivAt (x i) (v i s) s)
    (hlo : ∀ i, ∀ s ∈ Icc a b, HasDerivAt (lo i) (lo' i s) s)
    (hhi : ∀ i, ∀ s ∈ Icc a b, HasDerivAt (hi i) (hi' i s) s)
    (hinit : ∀ i, lo i a < x i a ∧ x i a < hi i a)
    (hfaces : ∀ s ∈ Ioo a b, (∀ j, lo j s ≤ x j s ∧ x j s ≤ hi j s) →
      ∀ i, (x i s = hi i s → v i s < hi' i s) ∧ (x i s = lo i s → lo' i s < v i s)) :
    ∀ s ∈ Icc a b, ∀ i, lo i s ≤ x i s ∧ x i s ≤ hi i s := by
  set K : Set ℝ := {s | ∀ i, lo i s ≤ x i s ∧ x i s ≤ hi i s} with hK
  suffices h : Icc a b ⊆ K from fun s hs ↦ h hs
  have hloc : ∀ i, ContinuousOn (lo i) (Icc a b) :=
    fun i s hs ↦ (hlo i s hs).continuousAt.continuousWithinAt
  have hhic : ∀ i, ContinuousOn (hi i) (Icc a b) :=
    fun i s hs ↦ (hhi i s hs).continuousAt.continuousWithinAt
  have hKc : IsClosed (K ∩ Icc a b) := by
    have hrepr : K ∩ Icc a b = Icc a b ∩ ⋂ i, ((Icc a b ∩ (fun s ↦ x i s - lo i s) ⁻¹' Ici 0) ∩
        (Icc a b ∩ (fun s ↦ hi i s - x i s) ⁻¹' Ici 0)) := by
      ext s
      simp only [hK, mem_inter_iff, mem_ofPred_eq, mem_iInter, mem_preimage, mem_Ici, sub_nonneg]
      constructor
      · rintro ⟨hB, hs⟩
        exact ⟨hs, fun i ↦ ⟨⟨hs, (hB i).1⟩, hs, (hB i).2⟩⟩
      · rintro ⟨hs, h⟩
        exact ⟨fun i ↦ ⟨(h i).1.2, (h i).2.2⟩, hs⟩
    rw [hrepr]
    refine isClosed_Icc.inter (isClosed_iInter fun i ↦ IsClosed.inter ?_ ?_)
    · exact ((hxc i).sub (hloc i)).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    · exact ((hhic i).sub (hxc i)).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have haK : a ∈ K := fun i ↦ ⟨(hinit i).1.le, (hinit i).2.le⟩
  refine hKc.Icc_subset_of_forall_mem_nhdsWithin haK ?_
  rintro t ⟨htK, hta, htb⟩
  have htab : t ∈ Icc a b := ⟨hta, htb.le⟩
  have hIoo : Ioo t b ⊆ Icc a b := fun y hy ↦ ⟨hta.trans hy.1.le, hy.2.le⟩
  have hle : 𝓝[>] t ≤ 𝓝[Icc a b] t := by
    rw [← nhdsWithin_Ioo_eq_nhdsGT htb]; exact nhdsWithin_mono t hIoo
  change ∀ᶠ s in 𝓝[>] t, ∀ i, lo i s ≤ x i s ∧ x i s ≤ hi i s
  refine eventually_all.2 fun i ↦ ?_
  have hxcw : ContinuousWithinAt (x i) (Icc a b) t := hxc i t htab
  have hlocw : ContinuousWithinAt (lo i) (Icc a b) t := hloc i t htab
  have hhicw : ContinuousWithinAt (hi i) (Icc a b) t := hhic i t htab
  refine Filter.Eventually.and ?_ ?_
  · rcases (htK i).1.lt_or_eq with hlt | heq
    · have hev : ∀ᶠ s in 𝓝[Icc a b] t, 0 < x i s - lo i s :=
        Filter.Tendsto.eventually_const_lt (sub_pos.2 hlt) (hxcw.sub hlocw).tendsto
      filter_upwards [hev.filter_mono hle] with s hs using (sub_pos.1 hs).le
    · have hta' : a < t :=
        lt_of_le_of_ne hta (fun h ↦ by rw [← h] at heq; exact (hinit i).1.ne heq)
      have htI : t ∈ Ioo a b := ⟨hta', htb⟩
      have hface : lo' i t < v i t := (hfaces t htI htK i).2 heq.symm
      have hd : HasDerivAt (fun s ↦ x i s - lo i s) (v i t - lo' i t) t :=
        (hxd i t htI).sub (hlo i t htab)
      filter_upwards [tube_invariant_piece_deriv_aux hd (sub_pos.2 hface)] with s hs
      linarith
  · rcases (htK i).2.lt_or_eq with hlt | heq
    · have hev : ∀ᶠ s in 𝓝[Icc a b] t, 0 < hi i s - x i s :=
        Filter.Tendsto.eventually_const_lt (sub_pos.2 hlt) (hhicw.sub hxcw).tendsto
      filter_upwards [hev.filter_mono hle] with s hs using (sub_pos.1 hs).le
    · have hta' : a < t :=
        lt_of_le_of_ne hta (fun h ↦ by rw [← h] at heq; exact (hinit i).2.ne heq)
      have htI : t ∈ Ioo a b := ⟨hta', htb⟩
      have hface : v i t < hi' i t := (hfaces t htI htK i).1 heq
      have hd : HasDerivAt (fun s ↦ hi i s - x i s) (hi' i t - v i t) t :=
        (hhi i t htab).sub (hxd i t htI)
      filter_upwards [tube_invariant_piece_deriv_aux hd (sub_pos.2 hface)] with s hs
      linarith

/-- Mean value theorem on an interval: for `g` with derivative `g'` on `[α, β]` and two points `p`,
`u` there, `g u = g p + g' c * (u - p)` for some `c ∈ [α, β]`. -/
theorem mv_enclosure_slope_aux {g g' : ℝ → ℝ} {α β : ℝ}
    (hg : ∀ ζ ∈ Icc α β, HasDerivAt g (g' ζ) ζ) {p u : ℝ} (hp : p ∈ Icc α β)
    (hu : u ∈ Icc α β) : ∃ c ∈ Icc α β, g u = g p + g' c * (u - p) := by
  rcases lt_trichotomy p u with hlt | heq | hgt
  · have hsub : Icc p u ⊆ Icc α β := Icc_subset_Icc hp.1 hu.2
    obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_slope g g' hlt
      (fun s hs ↦ (hg s (hsub hs)).continuousAt.continuousWithinAt)
      (fun s hs ↦ hg s (hsub (Ioo_subset_Icc_self hs)))
    refine ⟨c, hsub (Ioo_subset_Icc_self hc), ?_⟩
    have h1 : g u - g p = g' c * (u - p) := by
      rw [hc', div_mul_cancel₀ _ (sub_ne_zero.2 hlt.ne')]
    linear_combination h1
  · exact ⟨p, hp, by rw [heq]; ring⟩
  · have hsub : Icc u p ⊆ Icc α β := Icc_subset_Icc hu.1 hp.2
    obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_slope g g' hgt
      (fun s hs ↦ (hg s (hsub hs)).continuousAt.continuousWithinAt)
      (fun s hs ↦ hg s (hsub (Ioo_subset_Icc_self hs)))
    refine ⟨c, hsub (Ioo_subset_Icc_self hc), ?_⟩
    have h1 : g p - g u = g' c * (p - u) := by
      rw [hc', div_mul_cancel₀ _ (sub_ne_zero.2 hgt.ne')]
    linear_combination (-1 : ℝ) * h1

end BoussinesqBlowup.Num
