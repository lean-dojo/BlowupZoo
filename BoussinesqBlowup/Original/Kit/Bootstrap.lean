/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import PDE.Analysis.Calculus.Potential.Convex

public import BoussinesqBlowup.Kit.SmoothODE
import PDE.Fluid.Incompressible.ParametricPressure
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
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
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Echelon.Zsqrtd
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
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Presheaf
import Std.Tactic.BVDecide.Normalize.Prop

/-!
# Continuity arguments, gluing and flat functions

Principles for carrying statements along an interval and gluing smooth pieces.
`continuity_induction` is induction over the reals: a property that holds at `a`, whose set of
times of validity throughout is closed, and that always extends a little beyond such a time,
holds on all of `[a, b]`. `first_root_of_sign_change` finds the first zero of a function that is
positive on an interval `(a, lo]`. `pos_on_Icc_of_abs_log_le` keeps a function positive on
`[a, S]` while its product with a positive function stays within a fixed logarithmic distance of
its value at `a`. `gradient_of_curl_free_param` writes a curl-free planar field depending
smoothly on time as the gradient of a potential depending smoothly on time.
`contDiffOn_Icc_union_of_jets` and `contDiffOn_of_matching_jets` glue two smooth pieces whose
derivatives of all orders agree at the seam, and `iteratedFDerivWithin_eq_zero_of_flat` shows that
a jointly smooth function on `[a, b] × ℝ^2` that is flat at `t = a` in every space derivative has
all derivatives zero there.
-/

public section

noncomputable section
open Real Set Filter Topology
open scoped ContDiff

universe u

namespace BoussinesqBlowup
namespace Kit

open PDE

/-- Induction over the reals: if `P a` holds, the set of `t ∈ [a, b]` with `P` on all of `[a, t]` is
closed, and whenever `P` holds on `[a, t]` with `t < b` it also holds on some `[t, t + ε)`, then
`P` holds on all of `[a, b]`. -/
theorem continuity_induction (a b : ℝ) (hab : a ≤ b) (P : ℝ → Prop) (h0 : P a)
    (hclosed : IsClosed {t ∈ Icc a b | ∀ s ∈ Icc a t, P s})
    (hopen : ∀ t ∈ Ico a b, (∀ s ∈ Icc a t, P s) → ∃ ε > 0, ∀ s ∈ Ico t (t + ε), s ≤ b → P s) :
    ∀ t ∈ Icc a b, P t := by
  refine fun t ht ↦ ((hclosed.inter isClosed_Icc).mem_of_ge_of_forall_exists_gt
    ⟨⟨le_rfl, hab⟩, fun s hs ↦ le_antisymm hs.2 hs.1 ▸ h0⟩ hab ?_).2 t ht
  rintro m ⟨hmS, hm⟩
  obtain ⟨ε, hε, hext⟩ := hopen m hm hmS.2
  refine ⟨min b (m + ε / 2), ⟨⟨hm.1.trans (le_min hm.2.le (by linarith)), min_le_left _ _⟩,
    fun s hs ↦ ?_⟩, lt_min hm.2 (by linarith), min_le_left _ _⟩
  rcases le_or_gt s m with hsm | hsm
  · exact hmS.2 s ⟨hs.1, hsm⟩
  · exact hext s ⟨hsm.le, hs.2.trans_lt ((min_le_right _ _).trans_lt (by linarith))⟩
      (hs.2.trans (min_le_left _ _))

/-- The first root: for `a < lo`, a function continuous on `[lo, hi]`, positive on `(a, lo]` and
not positive somewhere in `[lo, hi]` has a zero `D* ∈ [lo, hi]` with `g` positive on `(a, D*)`. -/
theorem first_root_of_sign_change (g : ℝ → ℝ) (lo hi : ℝ) {a : ℝ} (hlo : a < lo)
    (hcont : ContinuousOn g (Icc lo hi)) (hpos : ∀ D, a < D → D ≤ lo → 0 < g D)
    (hneg : ∃ D₂ ∈ Icc lo hi, g D₂ ≤ 0) :
    ∃ Dstar ∈ Icc lo hi, g Dstar = 0 ∧ ∀ D, a < D → D < Dstar → 0 < g D := by
  set Z : Set ℝ := {D ∈ Icc lo hi | g D ≤ 0} with hZ
  have hZcl : IsClosed Z := by
    have : Z = Icc lo hi ∩ g ⁻¹' (Iic 0) := by rfl
    rw [this]
    exact hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  obtain ⟨D₂, hD₂, hgD₂⟩ := hneg
  have hne : Z.Nonempty := ⟨D₂, hD₂, hgD₂⟩
  have hbdd : BddBelow Z := ⟨lo, fun D hD ↦ hD.1.1⟩
  set Ds := sInf Z
  have hDsZ : Ds ∈ Z := hZcl.csInf_mem hne hbdd
  have hbefore : ∀ D, a < D → D < Ds → 0 < g D := by
    intro D hDa hDlt
    rcases le_or_gt D lo with hDlo | hDlo
    · exact hpos D hDa hDlo
    · by_contra hng
      rw [not_lt] at hng
      have hDZ : D ∈ Z := ⟨⟨hDlo.le, le_trans hDlt.le hDsZ.1.2⟩, hng⟩
      have : Ds ≤ D := csInf_le hbdd hDZ
      linarith
  refine ⟨Ds, hDsZ.1, ?_, hbefore⟩
  rcases eq_or_lt_of_le hDsZ.2 with h0 | h0
  · exact h0
  · exfalso
    have hglo : 0 < g lo := hpos lo hlo le_rfl
    have hloDs : lo ≤ Ds := hDsZ.1.1
    have hsub : Icc lo Ds ⊆ Icc lo hi := Icc_subset_Icc le_rfl hDsZ.1.2
    have hmem : (0 : ℝ) ∈ Icc (g Ds) (g lo) := ⟨h0.le, hglo.le⟩
    obtain ⟨c, hc, hgc⟩ := intermediate_value_Icc' hloDs (hcont.mono hsub) hmem
    have hcZ : c ∈ Z := ⟨⟨hc.1, le_trans hc.2 hDsZ.1.2⟩, hgc.le⟩
    have hle' : Ds ≤ c := csInf_le hbdd hcZ
    have hcne : c ≠ Ds := by grind
    exact hcne (le_antisymm hc.2 hle')

/-- Positivity from a logarithmic bound: let `ξ` and `y` be continuous on `[a, S]`, with `y`
positive there and `ξ a` positive. If `|log (ξ τ y τ / (ξ a y a))| ≤ ε` at every `τ ∈ [a, S]` such
that `ξ` is positive on `[a, τ]`, then `ξ` is positive on all of `[a, S]`. -/
theorem pos_on_Icc_of_abs_log_le {ξ y : ℝ → ℝ} {a S ε : ℝ} (hξ : ContinuousOn ξ (Icc a S))
    (hy : ContinuousOn y (Icc a S)) (hξa : 0 < ξ a) (hypos : ∀ t ∈ Icc a S, 0 < y t)
    (hlog : ∀ τ ∈ Icc a S, (∀ t ∈ Icc a τ, 0 < ξ t) →
      |Real.log (ξ τ * y τ / (ξ a * y a))| ≤ ε) :
    ∀ t ∈ Icc a S, 0 < ξ t := by
  by_contra hneg
  push Not at hneg
  set A : Set ℝ := {t ∈ Icc a S | ξ t ≤ 0}
  have hAne : A.Nonempty := by obtain ⟨t, ht, hle⟩ := hneg; exact ⟨t, ht, hle⟩
  have hAbdd : BddBelow A := ⟨a, fun t ht ↦ ht.1.1⟩
  have hAclosed : IsClosed A := hξ.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  set τ := sInf A
  have hτA : τ ∈ A := hAclosed.csInf_mem hAne hAbdd
  have hτI : τ ∈ Icc a S := hτA.1
  have hτle : ξ τ ≤ 0 := hτA.2
  have hbefore : ∀ t ∈ Ico a τ, 0 < ξ t := by
    intro t ht
    by_contra hle
    push Not at hle
    have htA : t ∈ A := ⟨⟨ht.1, ht.2.le.trans hτI.2⟩, hle⟩
    have := csInf_le hAbdd htA
    linarith [ht.2]
  have hτgt : a < τ := by
    rcases eq_or_lt_of_le hτI.1 with h | h
    · exfalso; rw [← h] at hτle; linarith
    · exact h
  have hw0 : 0 < ξ a * y a := mul_pos hξa (hypos a ⟨le_rfl, hτI.1.trans hτI.2⟩)
  have hwc : ContinuousOn (fun t ↦ ξ t * y t) (Icc a S) := hξ.mul hy
  set w : ℝ → ℝ := fun t ↦ ξ t * y t
  have hwτ : w τ ≤ 0 := by
    change ξ τ * y τ ≤ 0
    exact mul_nonpos_of_nonpos_of_nonneg hτle (hypos τ hτI).le
  have hwlow : ∀ t ∈ Ico a τ, Real.exp (-ε) * (ξ a * y a) ≤ w t := by
    intro t ht
    have htI' : t ∈ Icc a S := ⟨ht.1, ht.2.le.trans hτI.2⟩
    have hl := hlog t htI' (fun s hs ↦ hbefore s ⟨hs.1, lt_of_le_of_lt hs.2 ht.2⟩)
    have hwpos : 0 < w t := mul_pos (hbefore t ht) (hypos t htI')
    have h2 : Real.exp (-ε) ≤ Real.exp (Real.log (w t / (ξ a * y a))) :=
      Real.exp_le_exp.2 (abs_le.1 hl).1
    rw [Real.exp_log (div_pos hwpos hw0)] at h2
    rwa [le_div_iff₀ hw0] at h2
  have hwcτ : ContinuousWithinAt w (Icc a S) τ := hwc τ hτI
  rw [Metric.continuousWithinAt_iff] at hwcτ
  have hεpos : 0 < Real.exp (-ε) * (ξ a * y a) := mul_pos (Real.exp_pos _) hw0
  obtain ⟨δ, hδ, hclose⟩ := hwcτ (Real.exp (-ε) * (ξ a * y a)) hεpos
  set t' := max a (τ - δ / 2)
  have ht'1 : a ≤ t' := le_max_left _ _
  have ht'2 : t' < τ := max_lt hτgt (by linarith)
  have ht'3 : dist t' τ < δ := by
    rw [Real.dist_eq, abs_sub_comm, abs_of_pos (by linarith)]
    have : τ - δ / 2 ≤ t' := le_max_right _ _
    linarith
  have h := hclose ⟨ht'1, ht'2.le.trans hτI.2⟩ ht'3
  rw [Real.dist_eq] at h
  have hlow := hwlow t' ⟨ht'1, ht'2⟩
  have := (abs_lt.1 h).2
  linarith

/-- The potential of a smooth curl-free planar field: the gradient of
`x ↦ ∫_0^1 x · v(t x) dt` is `v`. -/
private theorem gradient_of_curl_free_param_aux_grad (v : R2 → R2) (hv : ContDiff ℝ ∞ v)
    (hcurl : ∀ x, curl2 v x = 0) :
    ∀ x, ∀ i : Fin 2, pd i (fun y ↦ ∫ t in (0 : ℝ)..1, inner ℝ y (v (t • y))) x = v x i := by
  intro x i
  have hp : (fun y ↦ ∫ t in (0 : ℝ)..1, inner ℝ y (v (t • y))) =
      IncompressibleFlow.normalizedPressure 0 (fun _ ↦ v) 0 := by
    funext y
    rw [IncompressibleFlow.normalizedPressure, intervalIntegral.integral_of_le zero_le_one,
      ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    simp [AffineMap.lineMap_apply_module, real_inner_comm]
  have hcomm : ∀ y (j k : Fin 2), pd j (fun z ↦ v z k) y = pd k (fun z ↦ v z j) y := by
    intro y j k
    have hc := sub_eq_zero.1 (hcurl y)
    fin_cases j <;> fin_cases k <;> first | rfl | exact hc | exact hc.symm
  have hg := IncompressibleFlow.hasGradientAt_normalizedPressure (g := fun _ ↦ v) convex_univ
    isOpen_univ (mem_univ 0) 0 (hv.differentiable (by simp)).differentiableOn
    (fun y _ ↦ EuclideanSpace.inner_fderiv_apply_comm_of_partialDeriv_comm v y
      (hv.differentiable (by simp) y) (hcomm y)) (mem_univ x)
  unfold pd
  rw [hp, hg.hasFDerivAt.fderiv]
  simp [e, EuclideanSpace.inner_single_right]

/-- The integrand `x · v_s(t x)` of the potential is jointly smooth in `(s, x, t)` when `v` is
jointly smooth in `(s, x)`. -/
private theorem gradient_of_curl_free_param_aux_integrand {V : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (c d : ℝ) (v : ℝ → V → V)
    (hv : ContDiffOn ℝ ∞ (fun z : ℝ × V ↦ v z.1 z.2) (Icc c d ×ˢ univ)) :
    ContDiffOn ℝ ∞ (fun w : (ℝ × V) × ℝ ↦ inner ℝ w.1.2 (v w.1.1 (w.2 • w.1.2)))
      ((Icc c d ×ˢ univ) ×ˢ Icc (0 : ℝ) 1) := by
  have hmap : ContDiff ℝ ∞ (fun w : (ℝ × V) × ℝ ↦ (w.1.1, w.2 • w.1.2)) :=
    (contDiff_fst.comp contDiff_fst).prodMk (contDiff_snd.smul (contDiff_snd.comp contDiff_fst))
  have hmaps : MapsTo (fun w : (ℝ × V) × ℝ ↦ (w.1.1, w.2 • w.1.2))
      ((Icc c d ×ˢ univ) ×ˢ Icc (0 : ℝ) 1)
      (Icc c d ×ˢ univ) := fun w hw ↦ ⟨hw.1.1, mem_univ _⟩
  have hV : ContDiffOn ℝ ∞ (fun w : (ℝ × V) × ℝ ↦ v w.1.1 (w.2 • w.1.2))
      ((Icc c d ×ˢ univ) ×ˢ Icc (0 : ℝ) 1) :=
    hv.comp hmap.contDiffOn hmaps
  have hX : ContDiffOn ℝ ∞ (fun w : (ℝ × V) × ℝ ↦ w.1.2) ((Icc c d ×ˢ univ) ×ˢ Icc (0 : ℝ) 1) :=
    (contDiff_snd.comp contDiff_fst).contDiffOn
  exact hX.inner ℝ hV

/-- The potential `(s, x) ↦ ∫_0^1 x · v_s(t x) dt` is jointly smooth on `[c, d] × V`. -/
theorem gradient_of_curl_free_param_aux_smooth {V : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [ProperSpace V] (c d : ℝ) (hcd : c < d) (v : ℝ → V → V)
    (hv : ContDiffOn ℝ ∞ (fun z : ℝ × V ↦ v z.1 z.2) (Icc c d ×ˢ univ)) :
    ContDiffOn ℝ ∞ (fun z : ℝ × V ↦ ∫ s in (0 : ℝ)..1, inner ℝ z.2 (v z.1 (s • z.2)))
      (Icc c d ×ˢ univ) := by
  have hS : Convex ℝ (Icc c d ×ˢ (univ : Set V)) := (convex_Icc c d).prod convex_univ
  have hSc : IsClosed (Icc c d ×ˢ (univ : Set V)) := isClosed_Icc.prod isClosed_univ
  have hU : UniqueDiffOn ℝ (Icc c d ×ˢ (univ : Set V)) :=
    (uniqueDiffOn_Icc hcd).prod uniqueDiffOn_univ
  have hf := gradient_of_curl_free_param_aux_integrand c d v hv
  rw [contDiffOn_infty]
  intro n
  have h0 := parametricPrimitive_core_contDiffOn_aux2 (Icc c d ×ˢ (univ : Set V)) hS hSc hU 0 1
    one_pos n (fun w : (ℝ × V) × ℝ ↦ inner ℝ w.1.2 (v w.1.1 (w.2 • w.1.2))) hf
  have hι : ContDiffOn ℝ n (fun z : ℝ × V ↦ ((1 : ℝ), z)) (Icc c d ×ˢ (univ : Set V)) :=
    (contDiff_const.prodMk contDiff_id).contDiffOn
  have hmaps : MapsTo (fun z : ℝ × V ↦ ((1 : ℝ), z)) (Icc c d ×ˢ (univ : Set V))
      (Icc (0 : ℝ) 1 ×ˢ (Icc c d ×ˢ (univ : Set V))) :=
    fun z hz ↦ ⟨⟨zero_le_one, le_rfl⟩, hz⟩
  exact h0.comp hι hmaps

/-- A convex set of reals with nonempty interior contains, around each of its points `t0`, a
nondegenerate closed interval that is a neighbourhood of `t0` within the set. -/
theorem gradient_of_curl_free_param_aux_interval (S : Set ℝ) (hS : Convex ℝ S)
    (hSo : (interior S).Nonempty) (t0 : ℝ) (ht0 : t0 ∈ S) :
    ∃ c d : ℝ, c < d ∧ t0 ∈ Icc c d ∧ Icc c d ⊆ S ∧ Icc c d ∈ 𝓝[S] t0 := by
  have hOC : S.OrdConnected := hS.ordConnected
  obtain ⟨y, hy⟩ := hSo
  have hyS : y ∈ S := interior_subset hy
  by_cases hint : t0 ∈ interior S
  · obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hint)
    refine ⟨t0 - ε / 2, t0 + ε / 2, by linarith, ⟨by linarith, by linarith⟩, ?_, ?_⟩
    · intro z hz
      apply hball
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hz.1, hz.2]
    · exact mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds (by linarith) (by linarith))
  · have hside : (∀ a ∈ S, t0 ≤ a) ∨ (∀ b ∈ S, b ≤ t0) := by
      by_contra h
      push Not at h
      obtain ⟨⟨a, haS, hat⟩, ⟨b, hbS, htb⟩⟩ := h
      apply hint
      rw [mem_interior_iff_mem_nhds]
      exact Filter.mem_of_superset (Ioo_mem_nhds hat htb)
        (fun z hz ↦ hOC.out haS hbS ⟨hz.1.le, hz.2.le⟩)
    have hyt : y ≠ t0 := fun h ↦ hint (h ▸ hy)
    rcases hside with hle | hge
    · have hlt : t0 < y := lt_of_le_of_ne (hle y hyS) hyt.symm
      refine ⟨t0, y, hlt, ⟨le_rfl, hlt.le⟩, hOC.out ht0 hyS, ?_⟩
      rw [mem_nhdsWithin]
      exact ⟨Iio y, isOpen_Iio, hlt, fun z hz ↦ ⟨hle z hz.2, le_of_lt hz.1⟩⟩
    · have hlt : y < t0 := lt_of_le_of_ne (hge y hyS) hyt
      refine ⟨y, t0, hlt, ⟨hlt.le, le_rfl⟩, hOC.out hyS ht0, ?_⟩
      rw [mem_nhdsWithin]
      exact ⟨Ioi y, isOpen_Ioi, hlt, fun z hz ↦ ⟨le_of_lt hz.1, hge z hz.2⟩⟩

/-- A curl-free planar field `v t` depending smoothly on `t` in a convex set `S` with nonempty
interior is the gradient of a potential `p t` jointly smooth in `(t, x)`. -/
theorem gradient_of_curl_free_param (S : Set ℝ) (hS : Convex ℝ S) (hSo : (interior S).Nonempty)
    (v : ℝ → R2 → R2)
    (hv : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ v z.1 z.2) (S ×ˢ univ))
    (hcurl : ∀ t ∈ S, ∀ x, curl2 (v t) x = 0) :
    ∃ p : ℝ → R2 → ℝ, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ p z.1 z.2) (S ×ˢ univ) ∧
      ∀ t ∈ S, ∀ x, ∀ i : Fin 2, pd i (p t) x = v t x i := by
  refine ⟨fun t x ↦ ∫ s in (0 : ℝ)..1, inner ℝ x (v t (s • x)), ?_, ?_⟩
  · rintro ⟨t0, x0⟩ ⟨ht0, -⟩
    obtain ⟨c, d, hcd, ht0J, hJS, hJn⟩ := gradient_of_curl_free_param_aux_interval S hS hSo t0 ht0
    have hsm := gradient_of_curl_free_param_aux_smooth c d hcd v
      (hv.mono (Set.prod_mono hJS subset_rfl))
    have hw := hsm (t0, x0) ⟨ht0J, mem_univ _⟩
    refine hw.mono_of_mem_nhdsWithin ?_
    rw [nhdsWithin_prod_eq, nhdsWithin_univ]
    exact Filter.prod_mem_prod hJn univ_mem
  · intro t ht x i
    have hw : ContDiff ℝ ∞ (v t) := by
      have h := hv.comp (contDiff_const.prodMk contDiff_id).contDiffOn
        (fun x (_ : x ∈ (univ : Set R2)) ↦ show ((t, x) : ℝ × R2) ∈ S ×ˢ univ from ⟨ht, mem_univ x⟩)
      exact contDiffOn_univ.1 h
    exact gradient_of_curl_free_param_aux_grad (v t) hw (hcurl t ht) x i

/-- The first derivative for `contDiffOn_Icc_union_of_jets`: a function smooth on `[a, b]` and on
`[b, c]` whose one-sided derivatives agree at `b` is differentiable on `[a, c]`, with derivative
equal to each piece's on its interval. -/
private theorem contDiffOn_Icc_union_of_jets_aux_deriv {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F]
    (a b c : ℝ) (hab : a < b) (hbc : b < c) (f : ℝ → F)
    (h1 : ContDiffOn ℝ ∞ f (Icc a b)) (h2 : ContDiffOn ℝ ∞ f (Icc b c))
    (hjet1 : derivWithin f (Icc a b) b = derivWithin f (Icc b c) b) :
    DifferentiableOn ℝ f (Icc a c) ∧
      EqOn (derivWithin f (Icc a c)) (derivWithin f (Icc a b)) (Icc a b) ∧
      EqOn (derivWithin f (Icc a c)) (derivWithin f (Icc b c)) (Icc b c) := by
  have hac : a < c := hab.trans hbc
  have d1 : DifferentiableOn ℝ f (Icc a b) := h1.differentiableOn (by simp)
  have d2 : DifferentiableOn ℝ f (Icc b c) := h2.differentiableOn (by simp)
  have nb1 : ∀ y ∈ Icc a b, y < b → Icc a b ∈ 𝓝[Icc a c] y := by
    intro y _ hyb
    rw [mem_nhdsWithin]
    exact ⟨Iio b, isOpen_Iio, hyb, fun z hz ↦ ⟨hz.2.1, le_of_lt hz.1⟩⟩
  have nb2 : ∀ y ∈ Icc b c, b < y → Icc b c ∈ 𝓝[Icc a c] y := by
    intro y _ hyb
    rw [mem_nhdsWithin]
    exact ⟨Ioi b, isOpen_Ioi, hyb, fun z hz ↦ ⟨le_of_lt hz.1, hz.2.2⟩⟩
  have hb1 : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  have hb2 : b ∈ Icc b c := ⟨le_rfl, hbc.le⟩
  have hderb : HasDerivWithinAt f (derivWithin f (Icc a b) b) (Icc a c) b := by
    have l := (d1 b hb1).hasDerivWithinAt
    have r := (d2 b hb2).hasDerivWithinAt
    rw [← hjet1] at r
    have := l.union r
    rwa [Icc_union_Icc_eq_Icc hab.le hbc.le] at this
  have hU : UniqueDiffOn ℝ (Icc a c) := uniqueDiffOn_Icc hac
  refine ⟨?_, ?_, ?_⟩
  · intro y hy
    rcases lt_trichotomy y b with hyb | hyb | hyb
    · exact (d1 y ⟨hy.1, hyb.le⟩).mono_of_mem_nhdsWithin (nb1 y ⟨hy.1, hyb.le⟩ hyb)
    · rw [hyb]; exact hderb.differentiableWithinAt
    · exact (d2 y ⟨hyb.le, hy.2⟩).mono_of_mem_nhdsWithin (nb2 y ⟨hyb.le, hy.2⟩ hyb)
  · intro y hy
    rcases eq_or_lt_of_le hy.2 with hyb | hyb
    · rw [hyb]; exact hderb.derivWithin (hU b ⟨hab.le, hbc.le⟩)
    · exact derivWithin_of_mem_nhdsWithin (nb1 y hy hyb) (hU y ⟨hy.1, hy.2.trans hbc.le⟩) (d1 y hy)
  · intro y hy
    rcases eq_or_lt_of_le hy.1 with hyb | hyb
    · rw [← hyb, hderb.derivWithin (hU b ⟨hab.le, hbc.le⟩), hjet1]
    · exact derivWithin_of_mem_nhdsWithin (nb2 y hy hyb) (hU y ⟨hab.le.trans hy.1, hy.2⟩) (d2 y hy)

/-- The induction for `contDiffOn_Icc_union_of_jets`: matching derivatives of all orders at `b`
make the glued function `C^m` on `[a, c]` for every `m`. -/
private theorem contDiffOn_Icc_union_of_jets_aux_glue {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F]
    (a b c : ℝ) (hab : a < b) (hbc : b < c) (m : ℕ) :
    ∀ f : ℝ → F, ContDiffOn ℝ ∞ f (Icc a b) → ContDiffOn ℝ ∞ f (Icc b c) →
      (∀ n : ℕ, iteratedDerivWithin n f (Icc a b) b = iteratedDerivWithin n f (Icc b c) b) →
      ContDiffOn ℝ m f (Icc a c) := by
  have hac : a < c := hab.trans hbc
  have hU : UniqueDiffOn ℝ (Icc a c) := uniqueDiffOn_Icc hac
  induction m with
  | zero =>
    intro f h1 h2 hjet
    have hj1 : derivWithin f (Icc a b) b = derivWithin f (Icc b c) b := by
      simpa only [iteratedDerivWithin_one] using hjet 1
    obtain ⟨hd, -, -⟩ := contDiffOn_Icc_union_of_jets_aux_deriv a b c hab hbc f h1 h2 hj1
    rw [Nat.cast_zero]
    exact contDiffOn_zero.2 hd.continuousOn
  | succ m ih =>
    intro f h1 h2 hjet
    have hj1 : derivWithin f (Icc a b) b = derivWithin f (Icc b c) b := by
      simpa only [iteratedDerivWithin_one] using hjet 1
    obtain ⟨hd, he1, he2⟩ := contDiffOn_Icc_union_of_jets_aux_deriv a b c hab hbc f h1 h2 hj1
    rw [Nat.cast_succ, contDiffOn_succ_iff_derivWithin hU]
    refine ⟨hd, by intro h; simp at h, ?_⟩
    apply ih
    · exact ((contDiffOn_infty_iff_derivWithin (uniqueDiffOn_Icc hab)).1 h1).2.congr he1
    · exact ((contDiffOn_infty_iff_derivWithin (uniqueDiffOn_Icc hbc)).1 h2).2.congr he2
    · intro n
      rw [iteratedDerivWithin_congr he1 ⟨hab.le, le_rfl⟩,
          iteratedDerivWithin_congr he2 ⟨le_rfl, hbc.le⟩,
        ← iteratedDerivWithin_succ', ← iteratedDerivWithin_succ']
      exact hjet (n + 1)

/-- Gluing on the line: a function smooth on `[a, b]` and on `[b, c]` whose derivatives of all
orders agree at `b` is smooth on `[a, c]`. -/
theorem contDiffOn_Icc_union_of_jets {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (a b c : ℝ)
    (hab : a < b) (hbc : b < c) (f : ℝ → F) (h1 : ContDiffOn ℝ ∞ f (Icc a b))
    (h2 : ContDiffOn ℝ ∞ f (Icc b c))
    (hjet : ∀ n : ℕ, iteratedDerivWithin n f (Icc a b) b = iteratedDerivWithin n f (Icc b c) b) :
    ContDiffOn ℝ ∞ f (Icc a c) := by
  rw [contDiffOn_infty]
  intro m
  exact contDiffOn_Icc_union_of_jets_aux_glue a b c hab hbc m f h1 h2 hjet

/-- Matching jets of all orders at `t = a` give matching first derivatives. -/
private theorem contDiffOn_of_matching_jets_aux_jet1 {E' F' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E']
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] (a b : ℝ) (hab : a < b) (f : ℝ × E' → F')
    (hjet : ∀ (k : ℕ) (x : E'),
      iteratedFDerivWithin ℝ k f (Iic a ×ˢ univ) (a, x) =
        iteratedFDerivWithin ℝ k f (Icc a b ×ˢ univ) (a, x))
    (x : E') : fderivWithin ℝ f (Iic a ×ˢ univ) (a, x) =
      fderivWithin ℝ f (Icc a b ×ˢ univ) (a, x) := by
  have hU1 : UniqueDiffOn ℝ (Iic a ×ˢ (univ : Set E')) :=
    (uniqueDiffOn_Iic a).prod uniqueDiffOn_univ
  have hU2 : UniqueDiffOn ℝ (Icc a b ×ˢ (univ : Set E')) :=
    (uniqueDiffOn_Icc hab).prod uniqueDiffOn_univ
  have hx1 : ((a, x) : ℝ × E') ∈ Iic a ×ˢ (univ : Set E') := ⟨mem_Iic.2 le_rfl, mem_univ _⟩
  have hx2 : ((a, x) : ℝ × E') ∈ Icc a b ×ˢ (univ : Set E') := ⟨⟨le_rfl, hab.le⟩, mem_univ _⟩
  refine ContinuousLinearMap.ext fun v ↦ ?_
  have e :=
    congrArg (fun M : ContinuousMultilinearMap ℝ (fun _ : Fin 1 ↦ ℝ × E') F' ↦ M (fun _ ↦ v))
        (hjet 1 x)
  simpa only [iteratedFDerivWithin_one_apply (hU1 _ hx1),
      iteratedFDerivWithin_one_apply (hU2 _ hx2)] using e

/-- The first derivative for `contDiffOn_of_matching_jets`: a function smooth on
`(-∞, a] × E'` and on `[a, b] × E'` with matching first derivatives along `t = a` is differentiable
on `(-∞, b] × E'`, with derivative equal to each piece's on its part. -/
private theorem contDiffOn_of_matching_jets_aux_deriv {E' F' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E']
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] (a b : ℝ) (hab : a < b) (f : ℝ × E' → F')
    (h1 : ContDiffOn ℝ ∞ f (Iic a ×ˢ univ)) (h2 : ContDiffOn ℝ ∞ f (Icc a b ×ˢ univ))
    (hjet1 : ∀ x : E', fderivWithin ℝ f (Iic a ×ˢ univ) (a, x) =
      fderivWithin ℝ f (Icc a b ×ˢ univ) (a, x)) :
    DifferentiableOn ℝ f (Iic b ×ˢ univ) ∧
      EqOn (fderivWithin ℝ f (Iic b ×ˢ univ)) (fderivWithin ℝ f (Iic a ×ˢ univ)) (Iic a ×ˢ univ) ∧
      EqOn (fderivWithin ℝ f (Iic b ×ˢ univ)) (fderivWithin ℝ f (Icc a b ×ˢ univ))
        (Icc a b ×ˢ univ) := by
  have d1 : DifferentiableOn ℝ f (Iic a ×ˢ univ) := h1.differentiableOn (by simp)
  have d2 : DifferentiableOn ℝ f (Icc a b ×ˢ univ) := h2.differentiableOn (by simp)
  have hunion : (Iic a ×ˢ (univ : Set E')) ∪ (Icc a b ×ˢ univ) = Iic b ×ˢ univ := by grind
  have nb1 : ∀ p : ℝ × E', p.1 < a → (Iic a ×ˢ (univ : Set E')) ∈ 𝓝[Iic b ×ˢ univ] p := by
    intro p hp
    rw [mem_nhdsWithin]
    exact ⟨Iio a ×ˢ univ, isOpen_Iio.prod isOpen_univ, ⟨hp, mem_univ _⟩,
      fun z hz ↦ ⟨mem_Iic.2 (le_of_lt (mem_Iio.1 hz.1.1)), mem_univ _⟩⟩
  have nb2 : ∀ p : ℝ × E', a < p.1 → (Icc a b ×ˢ (univ : Set E')) ∈ 𝓝[Iic b ×ˢ univ] p := by
    intro p hp
    rw [mem_nhdsWithin]
    exact ⟨Ioi a ×ˢ univ, isOpen_Ioi.prod isOpen_univ, ⟨hp, mem_univ _⟩,
      fun z hz ↦ ⟨⟨le_of_lt (mem_Ioi.1 hz.1.1), mem_Iic.1 hz.2.1⟩, mem_univ _⟩⟩
  have hU : UniqueDiffOn ℝ (Iic b ×ˢ (univ : Set E')) := (uniqueDiffOn_Iic b).prod uniqueDiffOn_univ
  have hderb : ∀ x : E', HasFDerivWithinAt f (fderivWithin ℝ f (Iic a ×ˢ univ) (a, x))
      (Iic b ×ˢ univ) (a, x) := by
    intro x
    have l := (d1 (a, x) ⟨mem_Iic.2 le_rfl, mem_univ _⟩).hasFDerivWithinAt
    have r := (d2 (a, x) ⟨⟨le_rfl, hab.le⟩, mem_univ _⟩).hasFDerivWithinAt
    rw [← hjet1 x] at r
    have := l.union r
    rwa [hunion] at this
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨t, x⟩ ⟨ht, -⟩
    replace ht : t ≤ b := ht
    rcases lt_trichotomy t a with hta | hta | hta
    · exact (d1 (t, x) ⟨mem_Iic.2 hta.le, mem_univ _⟩).mono_of_mem_nhdsWithin (nb1 (t, x) hta)
    · subst hta; exact (hderb x).differentiableWithinAt
    · exact (d2 (t, x) ⟨⟨hta.le, ht⟩, mem_univ _⟩).mono_of_mem_nhdsWithin (nb2 (t, x) hta)
  · rintro ⟨t, x⟩ ⟨ht, -⟩
    replace ht : t ≤ a := ht
    rcases eq_or_lt_of_le ht with hta | hta
    · rw [hta]; exact (hderb x).fderivWithin (hU (a, x) ⟨mem_Iic.2 hab.le, mem_univ _⟩)
    · exact fderivWithin_of_mem_nhdsWithin (nb1 (t, x) hta)
          (hU (t, x) ⟨mem_Iic.2 (ht.trans hab.le), mem_univ _⟩)
        (d1 (t, x) ⟨mem_Iic.2 ht, mem_univ _⟩)
  · rintro ⟨t, x⟩ ⟨ht, -⟩
    replace ht : a ≤ t ∧ t ≤ b := ht
    rcases eq_or_lt_of_le ht.1 with hta | hta
    · rw [← hta, (hderb x).fderivWithin (hU (a, x) ⟨mem_Iic.2 hab.le, mem_univ _⟩), hjet1 x]
    · exact fderivWithin_of_mem_nhdsWithin (nb2 (t, x) hta) (hU (t, x) ⟨mem_Iic.2 ht.2, mem_univ _⟩)
        (d2 (t, x) ⟨ht, mem_univ _⟩)

/-- The induction for `contDiffOn_of_matching_jets`: the glued function is `C^m` for every `m`. -/
private theorem contDiffOn_of_matching_jets_aux_glue {E' : Type u} [NormedAddCommGroup E']
    [NormedSpace ℝ E']
    (a b : ℝ) (hab : a < b) (m : ℕ) {F' : Type u} [NormedAddCommGroup F'] [NormedSpace ℝ F']
    (f : ℝ × E' → F')
    (h1 : ContDiffOn ℝ ∞ f (Iic a ×ˢ univ)) (h2 : ContDiffOn ℝ ∞ f (Icc a b ×ˢ univ))
    (hjet : ∀ (k : ℕ) (x : E'),
      iteratedFDerivWithin ℝ k f (Iic a ×ˢ univ) (a, x) =
        iteratedFDerivWithin ℝ k f (Icc a b ×ˢ univ) (a, x)) :
    ContDiffOn ℝ m f (Iic b ×ˢ univ) := by
  have hU : UniqueDiffOn ℝ (Iic b ×ˢ (univ : Set E')) := (uniqueDiffOn_Iic b).prod uniqueDiffOn_univ
  have hU1 : UniqueDiffOn ℝ (Iic a ×ˢ (univ : Set E')) :=
    (uniqueDiffOn_Iic a).prod uniqueDiffOn_univ
  have hU2 : UniqueDiffOn ℝ (Icc a b ×ˢ (univ : Set E')) :=
    (uniqueDiffOn_Icc hab).prod uniqueDiffOn_univ
  induction m generalizing F' with
  | zero =>
    obtain ⟨hd, -, -⟩ := contDiffOn_of_matching_jets_aux_deriv a b hab f h1 h2
      (contDiffOn_of_matching_jets_aux_jet1 a b hab f hjet)
    rw [Nat.cast_zero]
    exact contDiffOn_zero.2 hd.continuousOn
  | succ m ih =>
    obtain ⟨hd, he1, he2⟩ := contDiffOn_of_matching_jets_aux_deriv a b hab f h1 h2
      (contDiffOn_of_matching_jets_aux_jet1 a b hab f hjet)
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderivWithin hU]
    refine ⟨hd, by intro h; simp at h, ?_⟩
    apply ih (fderivWithin ℝ f (Iic b ×ˢ univ))
    · exact ((contDiffOn_infty_iff_fderivWithin hU1).1 h1).2.congr he1
    · exact ((contDiffOn_infty_iff_fderivWithin hU2).1 h2).2.congr he2
    · intro k x
      have hx1 : ((a, x) : ℝ × E') ∈ Iic a ×ˢ (univ : Set E') := ⟨mem_Iic.2 le_rfl, mem_univ _⟩
      have hx2 : ((a, x) : ℝ × E') ∈ Icc a b ×ˢ (univ : Set E') := ⟨⟨le_rfl, hab.le⟩, mem_univ _⟩
      rw [iteratedFDerivWithin_congr he1 hx1, iteratedFDerivWithin_congr he2 hx2]
      have e := hjet (k + 1) x
      rw [iteratedFDerivWithin_succ_eq_comp_right hU1 hx1,
          iteratedFDerivWithin_succ_eq_comp_right hU2 hx2] at e
      exact (continuousMultilinearCurryRightEquiv' ℝ k (ℝ × E') F').symm.injective e

/-- Gluing in time with a space parameter: a function smooth on `(-∞, a] × E'` and on `[a, b] × E'`
whose derivatives of all orders agree along `t = a` is smooth on `(-∞, b] × E'`. -/
theorem contDiffOn_of_matching_jets {E' F' : Type u} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] (a b : ℝ) (hab : a < b) (f : ℝ × E' → F')
    (h1 : ContDiffOn ℝ ∞ f (Iic a ×ˢ univ)) (h2 : ContDiffOn ℝ ∞ f (Icc a b ×ˢ univ))
    (hjet : ∀ (k : ℕ) (x : E'),
      iteratedFDerivWithin ℝ k f (Iic a ×ˢ univ) (a, x) =
        iteratedFDerivWithin ℝ k f (Icc a b ×ˢ univ) (a, x)) :
    ContDiffOn ℝ ∞ f (Iic b ×ˢ univ) := by
  rw [contDiffOn_infty]
  intro m
  exact contDiffOn_of_matching_jets_aux_glue a b hab m f h1 h2 hjet

/-- A smooth function on `[a, b]` that is `O((t - a)^n)` near `a` for every `n` has all derivatives
zero at `a`. -/
private theorem iteratedFDerivWithin_eq_zero_of_flat_aux_taylor_zero (a b : ℝ)
    (hab : a < b) (h : ℝ → ℝ)
    (hh : ContDiffOn ℝ ∞ h (Icc a b))
    (hflat : ∀ n : ℕ, ∃ C δ : ℝ, 0 < δ ∧ ∀ t ∈ Icc a b, t ≤ a + δ → |h t| ≤ C * (t - a) ^ n) :
    ∀ j : ℕ, iteratedDerivWithin j h (Icc a b) a = 0 := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  obtain ⟨C₁, hC₁⟩ := exists_taylor_mean_remainder_bound (f := h)
      (n := j) hab.le (hh.of_le (by exact_mod_cast le_top))
  obtain ⟨C₂, δ, hδ, hC₂⟩ := hflat (j + 1)
  have htay : ∀ t, taylorWithinEval h j (Icc a b) a t =
      ((j.factorial : ℝ)⁻¹ * (t - a) ^ j) * iteratedDerivWithin j h (Icc a b) a := by
    intro t
    rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_eq_zero, zero_add, smul_eq_mul]
    intro i hi
    rw [ih i (Finset.mem_range.1 hi), smul_zero]
  set D := iteratedDerivWithin j h (Icc a b) a
  have key : ∀ t ∈ Icc a b, t ≤ a + δ → |D| * (t - a) ^ j ≤
      (j.factorial : ℝ) * (|C₂| + |C₁|) * (t - a) ^ (j + 1) := by
    intro t ht htδ
    have h0 : 0 ≤ t - a := by linarith [ht.1]
    have e1 := hC₁ t ht
    rw [htay t, Real.norm_eq_abs] at e1
    have e2 := hC₂ t ht htδ
    have hj : (0 : ℝ) < (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
    have e3 : |(j.factorial : ℝ)⁻¹ * (t - a) ^ j * D| ≤ (|C₂| + |C₁|) * (t - a) ^ (j + 1) := by
      have := abs_sub_abs_le_abs_sub ((j.factorial : ℝ)⁻¹ * (t - a) ^ j * D) (h t)
      rw [abs_sub_comm] at this
      have e2' : |h t| ≤ |C₂| * (t - a) ^ (j + 1) :=
        e2.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg h0 _))
      have e1' : |h t - (j.factorial : ℝ)⁻¹ * (t - a) ^ j * D| ≤ |C₁| * (t - a) ^ (j + 1) :=
        e1.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg h0 _))
      nlinarith
    rw [abs_mul, abs_mul, abs_inv, abs_of_pos hj, abs_of_nonneg (pow_nonneg h0 _)] at e3
    have := mul_le_mul_of_nonneg_left e3 hj.le
    calc |D| * (t - a) ^ j = (j.factorial : ℝ) *
          ((j.factorial : ℝ)⁻¹ * (t - a) ^ j * |D|) := by field_simp
      _ ≤ (j.factorial : ℝ) * ((|C₂| + |C₁|) * (t - a) ^ (j + 1)) := this
      _ = (j.factorial : ℝ) * (|C₂| + |C₁|) * (t - a) ^ (j + 1) := by ring
  by_contra hne
  have hDpos : 0 < |D| := abs_pos.2 hne
  set K := (j.factorial : ℝ) * (|C₂| + |C₁|)
  have hK0 : 0 ≤ K := by positivity
  set ε := min (min δ (b - a)) (|D| / (2 * (K + 1)))
  have hε0 : 0 < ε := by positivity
  have hεδ : ε ≤ δ := (min_le_left _ _).trans (min_le_left _ _)
  have hεb : ε ≤ b - a := (min_le_left _ _).trans (min_le_right _ _)
  have hεD : ε ≤ |D| / (2 * (K + 1)) := min_le_right _ _
  have ht : a + ε ∈ Icc a b := ⟨by linarith, by linarith⟩
  have := key (a + ε) ht (by linarith)
  rw [show a + ε - a = ε by ring, pow_succ] at this
  have hεj : 0 < ε ^ j := pow_pos hε0 j
  have : |D| ≤ K * ε := by nlinarith
  have : K * ε ≤ K * (|D| / (2 * (K + 1))) := mul_le_mul_of_nonneg_left hεD hK0
  have : K * (|D| / (2 * (K + 1))) < |D| := by
    rw [mul_div_assoc']
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  linarith

/-- Conversely, a smooth function with all derivatives zero at `a` is at most `C (t - a)^n` on
`[a, b]` for every `n`. -/
private theorem iteratedFDerivWithin_eq_zero_of_flat_aux_taylor_flat (a b : ℝ)
    (hab : a < b) (h : ℝ → ℝ)
    (hh : ContDiffOn ℝ ∞ h (Icc a b))
    (hz : ∀ j : ℕ, iteratedDerivWithin j h (Icc a b) a = 0) (n : ℕ) :
    ∃ C : ℝ, ∀ t ∈ Icc a b, |h t| ≤ C * (t - a) ^ n := by
  cases n with
  | zero =>
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hh.continuousOn
    exact ⟨C, fun t ht ↦ by simpa using hC t ht⟩
  | succ n =>
    obtain ⟨C, hC⟩ := exists_taylor_mean_remainder_bound (f := h)
        (n := n) hab.le (hh.of_le (by exact_mod_cast le_top))
    refine ⟨C, fun t ht ↦ ?_⟩
    have e := hC t ht
    have htay : taylorWithinEval h n (Icc a b) a t = 0 := by
      rw [taylor_within_apply, Finset.sum_eq_zero]
      intro i _
      rw [hz i, smul_zero]
    rwa [htay, sub_zero, Real.norm_eq_abs] at e

/-- The derivative of a smooth function that is flat at `a` is flat at `a`. -/
theorem iteratedFDerivWithin_eq_zero_of_flat_aux_deriv_flat (a b : ℝ) (hab : a < b) (h : ℝ → ℝ)
    (hh : ContDiffOn ℝ ∞ h (Icc a b))
    (hflat : ∀ n : ℕ, ∃ C δ : ℝ, 0 < δ ∧ ∀ t ∈ Icc a b, t ≤ a + δ → |h t| ≤ C * (t - a) ^ n) :
    ∀ n : ℕ, ∃ C δ : ℝ, 0 < δ ∧ ∀ t ∈ Icc a b, t ≤ a + δ → |derivWithin h (Icc a b) t| ≤
      C * (t - a) ^ n := by
  have hz := iteratedFDerivWithin_eq_zero_of_flat_aux_taylor_zero a b hab h hh hflat
  have hh' : ContDiffOn ℝ ∞ (derivWithin h (Icc a b)) (Icc a b) :=
    ((contDiffOn_infty_iff_derivWithin (uniqueDiffOn_Icc hab)).1 hh).2
  have hz' : ∀ j : ℕ, iteratedDerivWithin j (derivWithin h (Icc a b)) (Icc a b) a = 0 := by
    intro j
    rw [← iteratedDerivWithin_succ']
    exact hz (j + 1)
  intro n
  obtain ⟨C, hC⟩ := iteratedFDerivWithin_eq_zero_of_flat_aux_taylor_flat a b hab _ hh' hz' n
  exact ⟨C, 1, one_pos, fun t ht _ ↦ hC t ht⟩

/-- On `Icc a b ×ˢ univ`, a smooth `H` has smooth time slices, and its derivative in the direction
`(1, 0)` is the time derivative of the slice. -/
theorem fderivWithin_prod_fst_eq_derivWithin {E F' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F'] [NormedSpace ℝ F']
    (a b : ℝ) (hab : a < b) (H : ℝ × E → F') (hH : ContDiffOn ℝ ∞ H (Icc a b ×ˢ univ))
    (t : ℝ) (ht : t ∈ Icc a b) (y : E) :
    ContDiffOn ℝ ∞ (fun s ↦ H (s, y)) (Icc a b) ∧
    fderivWithin ℝ H (Icc a b ×ˢ univ) (t, y) ((1 : ℝ), (0 : E)) =
      derivWithin (fun s ↦ H (s, y)) (Icc a b) t := by
  have hmap : ContDiff ℝ ∞ (fun s : ℝ ↦ ((s, y) : ℝ × E)) := contDiff_id.prodMk contDiff_const
  have hmaps : MapsTo (fun s : ℝ ↦ ((s, y) : ℝ × E)) (Icc a b) (Icc a b ×ˢ univ) :=
    fun s hs ↦ ⟨hs, mem_univ _⟩
  refine ⟨hH.comp hmap.contDiffOn hmaps, ?_⟩
  have hd : HasFDerivWithinAt H (fderivWithin ℝ H (Icc a b ×ˢ univ) (t, y))
      (Icc a b ×ˢ univ) (t, y) :=
    (hH.differentiableOn (by simp) (t, y) ⟨ht, mem_univ _⟩).hasFDerivWithinAt
  have hι : HasDerivWithinAt (fun s : ℝ ↦ ((s, y) : ℝ × E)) ((1 : ℝ), (0 : E)) (Icc a b) t :=
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t y)).hasDerivWithinAt
  have hcomp := hd.comp_hasDerivWithinAt t hι hmaps
  exact (hcomp.derivWithin (uniqueDiffOn_Icc hab t ht)).symm

/-- The support of a linear combination lies in the union of the supports. -/
theorem tsupport_comb_subset (G H : R2 → ℝ) (c d : ℝ) :
    tsupport (c • G + d • H) ⊆ tsupport G ∪ tsupport H := by
  have h1 : Function.support (c • G + d • H) ⊆ Function.support G ∪ Function.support H := by
    intro x hx
    by_contra h
    rw [Set.mem_union, not_or, Function.notMem_support, Function.notMem_support] at h
    apply hx
    simp [Pi.add_apply, Pi.smul_apply, h.1, h.2]
  calc tsupport (c • G + d • H) = closure (Function.support (c • G + d • H)) := rfl
    _ ⊆ closure (Function.support G ∪ Function.support H) := closure_mono h1
    _ = tsupport G ∪ tsupport H := by rw [closure_union]; rfl

/-- Iterated derivatives within `[0, Tst) × ℝ^2` and `[0, τ] × ℝ^2` agree below `τ`. -/
theorem iteratedFDerivWithin_slab_congr {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
    (Tst τ : ℝ) (hτ : τ < Tst)
    (G : ℝ × R2 → F') (n : ℕ) (z : ℝ × R2) (hz : z.1 < τ) :
    iteratedFDerivWithin ℝ n G (Ico 0 Tst ×ˢ univ) z =
      iteratedFDerivWithin ℝ n G (Icc 0 τ ×ˢ univ) z := by
  apply iteratedFDerivWithin_congr_set
  have hopen : Iio τ ×ˢ (univ : Set R2) ∈ 𝓝 z :=
    (isOpen_Iio.prod isOpen_univ).mem_nhds ⟨hz, mem_univ _⟩
  filter_upwards [hopen] with w hw
  have hw1 : w.1 < τ := hw.1
  simp only [eq_iff_iff]
  constructor
  · intro h; exact ⟨⟨h.1.1, hw1.le⟩, mem_univ _⟩
  · intro h; exact ⟨⟨h.1.1, lt_trans hw1 hτ⟩, mem_univ _⟩

/-- Smoothness on every `[0, τ]` with `τ < Tst` gives smoothness on `[0, Tst)`. -/
theorem contDiffOn_Ico_of_Icc {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
    (Tst : ℝ) (F : ℝ × R2 → F')
    (h : ∀ τ : ℝ, 0 < τ → τ < Tst → ContDiffOn ℝ ∞ F (Icc 0 τ ×ˢ univ)) :
    ContDiffOn ℝ ∞ F (Ico 0 Tst ×ˢ univ) := by
  rintro ⟨t, x⟩ ⟨ht, -⟩
  have ht0 : 0 ≤ t := ht.1
  have htT : t < Tst := ht.2
  have htτ : t < (t + Tst) / 2 := by linarith
  have hτT : (t + Tst) / 2 < Tst := by linarith
  have hc := h ((t + Tst) / 2) (by linarith) hτT (t, x) ⟨⟨ht0, htτ.le⟩, mem_univ _⟩
  refine hc.mono_of_mem_nhdsWithin ?_
  refine mem_nhdsWithin.2 ⟨Iio ((t + Tst) / 2) ×ˢ univ, isOpen_Iio.prod isOpen_univ,
      ⟨htτ, mem_univ _⟩, ?_⟩
  rintro ⟨s, y⟩ ⟨⟨hs1, -⟩, ⟨hs2, -⟩⟩
  exact ⟨⟨hs2.1, le_of_lt hs1⟩, mem_univ _⟩

/-- The derivative within `[a, b] × ℝ^2` in a space direction `(0, v)` is the space derivative of
the time slice. -/
theorem iteratedFDerivWithin_eq_zero_of_flat_aux_slice_x {F' : Type*} [NormedAddCommGroup F']
    [NormedSpace ℝ F']
    (a b : ℝ) (H : ℝ × R2 → F') (hH : ContDiffOn ℝ ∞ H (Icc a b ×ˢ univ))
    (t : ℝ) (ht : t ∈ Icc a b) (y v : R2) :
    fderivWithin ℝ H (Icc a b ×ˢ univ) (t, y) ((0 : ℝ), v) = fderiv ℝ (fun y' ↦ H (t, y')) y v := by
  have h := (fderiv_slice_contDiffOn (fun t' y' ↦ H (t', y')) a b hH).1 t ht y
  rw [h.fderiv]
  simp

/-- Differentiating the evaluation of a family of continuous linear maps at a fixed vector commutes
with the evaluation. -/
theorem iteratedFDerivWithin_eq_zero_of_flat_aux_eval_clm {F' : Type*} [NormedAddCommGroup F']
    [NormedSpace ℝ F']
    (D : ℝ × R2 → (ℝ × R2 →L[ℝ] F')) (S : Set (ℝ × R2)) (p : ℝ × R2)
    (hD : DifferentiableWithinAt ℝ D S p) (hU : UniqueDiffWithinAt ℝ S p) (v u : ℝ × R2) :
    fderivWithin ℝ (fun q ↦ D q v) S p u = (fderivWithin ℝ D S p u) v := by
  rw [fderivWithin_clm_apply hU hD (differentiableWithinAt_const v)]
  simp [fderivWithin_const_apply]

/-- Differentiating the evaluation of a family of continuous multilinear maps at fixed vectors
commutes with the evaluation. -/
theorem iteratedFDerivWithin_eq_zero_of_flat_aux_eval_cmm {k : ℕ}
    (G : ℝ × R2 → ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ ℝ × R2) ℝ)
    (S : Set (ℝ × R2)) (p : ℝ × R2)
    (hG : DifferentiableWithinAt ℝ G S p) (hU : UniqueDiffWithinAt ℝ S p)
    (m : Fin k → ℝ × R2) (u : ℝ × R2) :
    fderivWithin ℝ (fun q ↦ G q m) S p u = (fderivWithin ℝ G S p u) m := by
  rw [fderivWithin_continuousMultilinear_apply_const hU hG m]
  simp

/-- One time derivative and one space partial commute for a jointly smooth function on
`[a, b] × ℝ^2`. -/
theorem iteratedFDerivWithin_eq_zero_of_flat_aux_comm1 (a b : ℝ) (hab : a < b) (K : ℝ × R2 → ℝ)
    (hK : ContDiffOn ℝ ∞ K (Icc a b ×ˢ univ)) (t : ℝ) (ht : t ∈ Icc a b) (x : R2) (i : Fin 2) :
    ∂[i] (fun y ↦ derivWithin (fun s ↦ K (s, y)) (Icc a b) t) x =
      derivWithin (fun s ↦ ∂[i] (fun y ↦ K (s, y)) x) (Icc a b) t := by
  have hU : UniqueDiffOn ℝ (Icc a b ×ˢ (univ : Set R2)) :=
    (uniqueDiffOn_Icc hab).prod uniqueDiffOn_univ
  have hmem : ((t, x) : ℝ × R2) ∈ Icc a b ×ˢ (univ : Set R2) := ⟨ht, mem_univ _⟩
  set DK := fderivWithin ℝ K (Icc a b ×ˢ univ)
  have hDK : ContDiffOn ℝ ∞ DK (Icc a b ×ˢ univ) := ((contDiffOn_infty_iff_fderivWithin hU).1 hK).2
  have hDKd : DifferentiableWithinAt ℝ DK (Icc a b ×ˢ univ) (t, x) :=
    hDK.differentiableOn (by simp) (t, x) hmem
  have step1 : (fun y ↦ derivWithin (fun s ↦ K (s, y)) (Icc a b) t) = fun y ↦
      DK (t, y) ((1 : ℝ), (0 : R2)) := by
    funext y
    exact (fderivWithin_prod_fst_eq_derivWithin a b hab K hK t ht y).2.symm
  have lhs : ∂[i] (fun y ↦ derivWithin (fun s ↦ K (s, y)) (Icc a b) t) x =
      (fderivWithin ℝ DK (Icc a b ×ˢ univ) (t, x) ((0 : ℝ), EuclideanSpace.single i (1 : ℝ)))
        ((1 : ℝ), (0 : R2)) := by
    rw [step1]
    unfold PDE.partialDeriv
    have h2 := iteratedFDerivWithin_eq_zero_of_flat_aux_slice_x a b (fun p ↦
        DK p ((1 : ℝ), (0 : R2)))
      (hDK.clm_apply contDiffOn_const) t ht x (EuclideanSpace.single i (1 : ℝ))
    rw [← h2]
    exact iteratedFDerivWithin_eq_zero_of_flat_aux_eval_clm DK _ (t, x) hDKd (hU _ hmem) _ _
  have step2 : EqOn (fun s ↦ ∂[i] (fun y ↦ K (s, y)) x) (fun s ↦
      DK (s, x) ((0 : ℝ), EuclideanSpace.single i (1 : ℝ)))
      (Icc a b) := by
    intro s hs
    change fderiv ℝ (fun y ↦ K (s, y)) x (EuclideanSpace.single i (1 : ℝ)) =
        DK (s, x) ((0 : ℝ), EuclideanSpace.single i (1 : ℝ))
    exact (iteratedFDerivWithin_eq_zero_of_flat_aux_slice_x a b K hK s hs x
        (EuclideanSpace.single i (1 : ℝ))).symm
  have rhs : derivWithin (fun s ↦ ∂[i] (fun y ↦ K (s, y)) x) (Icc a b) t =
      (fderivWithin ℝ DK (Icc a b ×ˢ univ) (t, x) ((1 : ℝ), (0 : R2))) ((0 : ℝ),
        EuclideanSpace.single i (1 : ℝ)) := by
    rw [derivWithin_congr step2 (step2 ht)]
    have h3 :=
      (fderivWithin_prod_fst_eq_derivWithin a b hab (fun p ↦
          DK p ((0 : ℝ), EuclideanSpace.single i (1 : ℝ)))
      (hDK.clm_apply contDiffOn_const) t ht x).2
    rw [← h3]
    exact iteratedFDerivWithin_eq_zero_of_flat_aux_eval_clm DK _ (t, x) hDKd (hU _ hmem) _ _
  have hsym : IsSymmSndFDerivWithinAt ℝ K (Icc a b ×ˢ univ) (t, x) := by
    apply (hK (t, x) hmem).isSymmSndFDerivWithinAt (n := ∞)
      (by rw [minSmoothness_of_isRCLikeNormedField]; norm_cast) hU _ hmem
    rw [closure_interior_Icc_prod_univ (X := R2) hab]
    exact hmem
  rw [lhs, rhs]
  exact hsym _ _

/-- A time derivative commutes with every iterated partial in space for a jointly smooth function
on `[a, b] × ℝ^2`. -/
theorem iteratedFDerivWithin_eq_zero_of_flat_aux_comm (a b : ℝ) (hab : a < b) (w : List (Fin 2)) :
    ∀ (H : ℝ × R2 → ℝ), ContDiffOn ℝ ∞ H (Icc a b ×ˢ univ) → ∀ t ∈ Icc a b, ∀ x : R2,
      iteratedPartialDeriv w (fun y ↦ derivWithin (fun s ↦ H (s, y)) (Icc a b) t) x =
        derivWithin (fun s ↦ iteratedPartialDeriv w (fun y ↦ H (s, y)) x) (Icc a b) t := by
  induction w with
  | nil => intro H _ t _ x; rfl
  | cons i w ih =>
    intro H hH t ht x
    have hK := (iterPartial_slice_contDiffOn (fun s y ↦ H (s, y)) a b hH w).1
    have hfun : iteratedPartialDeriv w (fun y ↦ derivWithin (fun s ↦ H (s, y)) (Icc a b) t) =
        fun y ↦ derivWithin (fun s ↦ iteratedPartialDeriv w (fun y' ↦ H (s, y')) y)
          (Icc a b) t := by
      grind
    change ∂[i] (iteratedPartialDeriv w (fun y ↦ derivWithin (fun s ↦ H (s, y)) (Icc a b) t)) x =
      derivWithin (fun s ↦ ∂[i] (iteratedPartialDeriv w (fun y ↦ H (s, y))) x) (Icc a b) t
    rw [hfun]
    exact iteratedFDerivWithin_eq_zero_of_flat_aux_comm1 a b hab
      (fun p ↦ iteratedPartialDeriv w (fun y' ↦ H (p.1, y')) p.2) hK t ht x i

/-- The induction for `iteratedFDerivWithin_eq_zero_of_flat`: if every iterated partial in space is
flat at `t = a`, then every space partial of every coordinate component of the joint `k`-th
derivative is flat at `t = a` too. -/
private theorem iteratedFDerivWithin_eq_zero_of_flat_aux_main (a b : ℝ) (hab : a < b)
    (F : ℝ × R2 → ℝ)
    (hF : ContDiffOn ℝ ∞ F (Icc a b ×ˢ univ))
    (hflat : ∀ (w : List (Fin 2)) (n : ℕ) (x : R2), ∃ C δ : ℝ, 0 < δ ∧
      ∀ t ∈ Icc a b, t ≤ a + δ → |iteratedPartialDeriv w (fun y ↦ F (t, y)) x| ≤
        C * (t - a) ^ n) (k : ℕ) :
    ∀ (wd : Fin k → Option (Fin 2)) (w : List (Fin 2)) (x : R2) (n : ℕ), ∃ C δ : ℝ, 0 < δ ∧
      ∀ t ∈ Icc a b, t ≤ a + δ →
        |iteratedPartialDeriv w (fun y ↦ iteratedFDerivWithin ℝ k F (Icc a b ×ˢ univ) (t, y)
          (fun j ↦ (wd j).elim ((1 : ℝ), (0 : R2)) (fun i ↦
            ((0 : ℝ), EuclideanSpace.single i (1 : ℝ))))) x| ≤ C * (t - a) ^ n := by
  have hU : UniqueDiffOn ℝ (Icc a b ×ˢ (univ : Set R2)) :=
    (uniqueDiffOn_Icc hab).prod uniqueDiffOn_univ
  induction k with
  | zero =>
    intro wd w x n
    simpa only [iteratedFDerivWithin_zero_apply] using hflat w n x
  | succ k ih =>
    intro wd w x n
    set m : Fin k → ℝ × R2 :=
      fun j ↦ (wd j.succ).elim ((1 : ℝ), (0 : R2)) (fun i ↦
          ((0 : ℝ), EuclideanSpace.single i (1 : ℝ)))
    set H : ℝ × R2 → ℝ := fun p ↦ iteratedFDerivWithin ℝ k F (Icc a b ×ˢ univ) p m
    have hG : ContDiffOn ℝ ∞ (iteratedFDerivWithin ℝ k F (Icc a b ×ˢ univ)) (Icc a b ×ˢ univ) :=
      fun p hp ↦ (hF p hp).iteratedFDerivWithin_right (m := ∞) hU (by norm_cast) hp
    have hH : ContDiffOn ℝ ∞ H (Icc a b ×ˢ univ) :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ ℝ × R2) ℝ m).contDiff.comp_contDiffOn hG
    have hpeel : ∀ t ∈ Icc a b, ∀ y : R2,
        iteratedFDerivWithin ℝ (k + 1) F (Icc a b ×ˢ univ) (t, y)
            (fun j ↦ (wd j).elim ((1 : ℝ), (0 : R2)) (fun i ↦
              ((0 : ℝ), EuclideanSpace.single i (1 : ℝ)))) =
          fderivWithin ℝ H (Icc a b ×ˢ univ) (t, y) ((wd 0).elim ((1 : ℝ), (0 : R2)) (fun i ↦
            ((0 : ℝ), EuclideanSpace.single i (1 : ℝ)))) := by
      intro t ht y
      rw [iteratedFDerivWithin_succ_apply_left]
      rw [iteratedFDerivWithin_eq_zero_of_flat_aux_eval_cmm _ _ (t, y)
        (hG.differentiableOn (by simp) (t, y) ⟨ht, mem_univ _⟩) (hU _ ⟨ht, mem_univ _⟩)]
      rfl
    cases h0 : wd 0 with
    | none =>
      have hsl := iterPartial_slice_contDiffOn (fun s y ↦ H (s, y)) a b hH w
      have hsmooth : ContDiffOn ℝ ∞ (fun s ↦
          iteratedPartialDeriv w (fun y ↦ H (s, y)) x) (Icc a b) :=
        hsl.1.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun s hs ↦ ⟨hs, mem_univ _⟩)
      have hfl : ∀ n : ℕ, ∃ C δ : ℝ, 0 < δ ∧ ∀ t ∈ Icc a b, t ≤ a + δ →
          |iteratedPartialDeriv w (fun y ↦ H (t, y)) x| ≤ C * (t - a) ^ n :=
            fun n ↦ ih (fun j ↦ wd j.succ) w x n
      obtain ⟨C, δ, hδ, hC⟩ :=
        iteratedFDerivWithin_eq_zero_of_flat_aux_deriv_flat a b hab _ hsmooth hfl n
      refine ⟨C, δ, hδ, fun t ht htδ ↦ ?_⟩
      have hfun : (fun y ↦ iteratedFDerivWithin ℝ (k + 1) F (Icc a b ×ˢ univ) (t, y)
            (fun j ↦ (wd j).elim ((1 : ℝ), (0 : R2)) (fun i ↦
              ((0 : ℝ), EuclideanSpace.single i (1 : ℝ))))) =
          fun y ↦ derivWithin (fun s ↦ H (s, y)) (Icc a b) t := by
        funext y
        rw [hpeel t ht y, h0]
        exact (fderivWithin_prod_fst_eq_derivWithin a b hab H hH t ht y).2
      rw [hfun, iteratedFDerivWithin_eq_zero_of_flat_aux_comm a b hab w H hH t ht x]
      exact hC t ht htδ
    | some i =>
      obtain ⟨C, δ, hδ, hC⟩ := ih (fun j ↦ wd j.succ) (w ++ [i]) x n
      refine ⟨C, δ, hδ, fun t ht htδ ↦ ?_⟩
      have hfun : (fun y ↦ iteratedFDerivWithin ℝ (k + 1) F (Icc a b ×ˢ univ) (t, y)
            (fun j ↦ (wd j).elim ((1 : ℝ), (0 : R2)) (fun i ↦
              ((0 : ℝ), EuclideanSpace.single i (1 : ℝ))))) =
          iteratedPartialDeriv [i] (fun y ↦ H (t, y)) := by
        funext y
        rw [hpeel t ht y, h0]
        exact iteratedFDerivWithin_eq_zero_of_flat_aux_slice_x a b H hH t ht y
            (EuclideanSpace.single i (1 : ℝ))
      rw [hfun, ← Analysis.iterPartial_append]
      exact hC t ht htδ

/-- A vector of `ℝ × ℝ^2` is the sum of its time and two space coordinates times the matching basis
vectors. -/
theorem iteratedFDerivWithin_eq_zero_of_flat_aux_decomp (v : ℝ × R2) :
    v = ∑ o : Option (Fin 2), (o.elim v.1 (fun i ↦ v.2 i)) •
      (o.elim ((1 : ℝ), (0 : R2)) (fun i ↦ ((0 : ℝ), EuclideanSpace.single i (1 : ℝ)))) := by
  rw [Fintype.sum_option, Fin.sum_univ_two]
  ext
  · simp
  · rename_i j
    fin_cases j <;> simp

/-- A jointly smooth function on `[a, b] × ℝ^2` whose iterated partials in space are all
`O((t - a)^n)` near `t = a` for every `n` has all joint derivatives zero at `t = a`. -/
theorem iteratedFDerivWithin_eq_zero_of_flat (a b : ℝ) (hab : a < b) (F : ℝ × R2 → ℝ)
    (hF : ContDiffOn ℝ ∞ F (Icc a b ×ˢ univ))
    (hflat : ∀ (w : List (Fin 2)) (n : ℕ) (x : R2), ∃ C δ : ℝ, 0 < δ ∧
      ∀ t ∈ Icc a b, t ≤ a + δ → |iteratedPartialDeriv w (fun y ↦ F (t, y)) x| ≤ C * (t - a) ^ n) :
    ∀ (k : ℕ) (x : R2), iteratedFDerivWithin ℝ k F (Icc a b ×ˢ univ) (a, x) = 0 := by
  intro k x
  have hz : ∀ wd : Fin k → Option (Fin 2), iteratedFDerivWithin ℝ k F (Icc a b ×ˢ univ) (a, x)
      (fun j ↦ (wd j).elim ((1 : ℝ), (0 : R2)) (fun i ↦
        ((0 : ℝ), EuclideanSpace.single i (1 : ℝ)))) = 0 := by
    intro wd
    obtain ⟨C, δ, hδ, hC⟩ := iteratedFDerivWithin_eq_zero_of_flat_aux_main a b hab F hF
        hflat k wd [] x 1
    have h := hC a ⟨le_rfl, hab.le⟩ (by linarith)
    simp only [iteratedPartialDeriv_word, sub_self, pow_one, mul_zero] at h
    exact abs_nonpos_iff.1 h
  ext M
  have hM : M = fun j ↦ ∑ o : Option (Fin 2), ((fun j o ↦ o.elim (M j).1 (fun i ↦ (M j).2 i)) j o) •
      (o.elim ((1 : ℝ), (0 : R2)) (fun i ↦ ((0 : ℝ), EuclideanSpace.single i (1 : ℝ)))) := by
    funext j
    exact iteratedFDerivWithin_eq_zero_of_flat_aux_decomp (M j)
  rw [hM, ContinuousMultilinearMap.map_sum]
  simp only [zero_apply]
  apply Finset.sum_eq_zero
  intro r _
  rw [ContinuousMultilinearMap.map_smul_univ, hz r, smul_zero]

end Kit
end BoussinesqBlowup
