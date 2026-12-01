/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Kit.ODE
public import AffineCore.Statement.Protocol.ODEDefs
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Analysis.Calculus.FDeriv.Extend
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
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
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
import Mathlib.Topology.Sheaves.Presheaf

/-!
# Solutions of ordinary differential equations on intervals

Facts about `ODE.SolvesOn`, a solution of `x' = v t x` on `[a, b]` with values in a set `U`:
restriction to a subinterval (`mono`), changing the field or the solution where they agree
(`congr_field`, `congr`), continuity and one-sided derivatives at the ends, uniqueness for a
uniformly Lipschitz field (`unique`), smoothness for a smooth field (`contDiffOn`) and gluing two
solutions end to end (`append`). `induction_Icc` proves a property throughout `[a, b]` from
its initial value, closure under left limits and extension to the right.
-/

public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace AffineCore
namespace ODE

/-- Continuous induction on `[a, b]`: a property holds throughout the interval if it holds at
`a`, passes to each time from all earlier times, and extends a little to the right. -/
theorem induction_Icc {a b : ℝ} (hab : a ≤ b) (P : ℝ → Prop) (h0 : P a)
    (hleft : ∀ t ∈ Ioc a b, (∀ s ∈ Ico a t, P s) → P t)
    (hright : ∀ t ∈ Ico a b, (∀ s ∈ Icc a t, P s) → ∃ ε > 0, ∀ s ∈ Ioc t (t + ε), s ≤ b → P s) :
    ∀ t ∈ Icc a b, P t := by
  set T : Set ℝ := {t ∈ Icc a b | ∀ s ∈ Icc a t, P s} with hT
  have haT : a ∈ T := ⟨⟨le_rfl, hab⟩, fun s hs ↦ by
    have : s = a := le_antisymm hs.2 hs.1
    rw [this]; exact h0⟩
  have hne : T.Nonempty := ⟨a, haT⟩
  have hbdd : BddAbove T := ⟨b, fun t ht ↦ ht.1.2⟩
  set m := sSup T with hm
  have ham : a ≤ m := le_csSup hbdd haT
  have hmb : m ≤ b := csSup_le hne (fun t ht ↦ ht.1.2)
  have hbelow : ∀ s ∈ Ico a m, P s := by
    intro s hs
    obtain ⟨t, htT, hst⟩ := exists_lt_of_lt_csSup hne hs.2
    exact htT.2 s ⟨hs.1, hst.le⟩
  have hPm : P m := by
    rcases eq_or_lt_of_le ham with h | h
    · rw [← h]; exact h0
    · exact hleft m ⟨h, hmb⟩ hbelow
  have hmT : m ∈ T := ⟨⟨ham, hmb⟩, fun s hs ↦ by
    rcases eq_or_lt_of_le hs.2 with h | h
    · rw [h]; exact hPm
    · exact hbelow s ⟨hs.1, h⟩⟩
  have hmeq : m = b := by
    by_contra hne'
    have hlt : m < b := lt_of_le_of_ne hmb hne'
    obtain ⟨ε, hε, hext⟩ := hright m ⟨ham, hlt⟩ hmT.2
    set t' := min b (m + ε) with ht'
    have ht'T : t' ∈ T := by
      refine ⟨⟨ham.trans (le_min hlt.le (by linarith)), min_le_left _ _⟩, fun s hs ↦ ?_⟩
      rcases le_or_gt s m with hsm | hsm
      · exact hmT.2 s ⟨hs.1, hsm⟩
      · exact hext s ⟨hsm, hs.2.trans (min_le_right _ _)⟩ (hs.2.trans (min_le_left _ _))
    have h1 : t' ≤ m := le_csSup hbdd ht'T
    have h2 : m < t' := lt_min hlt (by linarith)
    exact absurd h1 (not_le.2 h2)
  intro t ht
  exact hmT.2 t ⟨ht.1, hmeq ▸ ht.2⟩

namespace SolvesOn

/-- A solution restricts to any closed subinterval. -/
theorem mono {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {v : ℝ → E → E} {U : Set E}
    {a : ℝ} {b : ℝ} {a' : ℝ} {b' : ℝ} {x : ℝ → E} (h : SolvesOn v U a b x) (ha : a ≤ a')
    (hb : b' ≤ b) : SolvesOn v U a' b' x where
  cont := h.cont.mono (Icc_subset_Icc ha hb)
  derivAt := fun t ht ↦ h.derivAt t ⟨lt_of_le_of_lt ha ht.1, lt_of_lt_of_le ht.2 hb⟩
  mem := fun t ht ↦ h.mem t (Icc_subset_Icc ha hb ht)

/-- Changing the vector field along a solution leaves it a solution when the two fields agree
at every interior point of the trajectory. -/
theorem congr_field {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {v : ℝ → E → E}
    {w : ℝ → E → E} {U : Set E} {a : ℝ} {b : ℝ} {x : ℝ → E} (h : SolvesOn v U a b x)
    (hvw : ∀ t ∈ Ioo a b, v t (x t) = w t (x t)) :
    SolvesOn w U a b x where
  cont := h.cont
  derivAt := fun t ht ↦ hvw t ht ▸ h.derivAt t ht
  mem := h.mem

/-- A curve that agrees with a solution on the closed interval is a solution there too. -/
theorem congr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {v : ℝ → E → E} {U : Set E}
    {a : ℝ} {b : ℝ} {x : ℝ → E} {y : ℝ → E} (h : SolvesOn v U a b x) (hxy : EqOn x y (Icc a b)) :
    SolvesOn v U a b y where
  cont := h.cont.congr (fun t ht ↦ (hxy ht).symm)
  derivAt := by
    intro t ht
    have hev : ∀ᶠ s in 𝓝 t, x s = y s :=
      Filter.eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) (fun s hs ↦ hxy (Ioo_subset_Icc_self hs))
    have := (h.derivAt t ht).congr_of_eventuallyEq (hev.mono (fun s hs ↦ hs.symm))
    rw [← hxy (Ioo_subset_Icc_self ht)]
    exact this
  mem := fun t ht ↦ hxy ht ▸ h.mem t ht

/-- An ODE solution is continuous on its closed time interval. -/
theorem continuousOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {v : ℝ → E → E}
    {U : Set E} {a : ℝ} {b : ℝ} {x : ℝ → E} (h : SolvesOn v U a b x) :
    ContinuousOn x (Icc a b) := h.cont

/-- A solution has the prescribed right derivative at the initial time when its velocity
along the trajectory converges to the initial velocity. -/
theorem hasDerivWithinAt_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {v : ℝ → E → E}
    {U : Set E} {a : ℝ} {b : ℝ} {x : ℝ → E} (h : SolvesOn v U a b x) (hab : a < b)
    (hlim : Tendsto (fun t ↦ v t (x t)) (𝓝[>] a) (𝓝 (v a (x a)))) :
    HasDerivWithinAt x (v a (x a)) (Icc a b) a :=
  BoussinesqBlowup.Kit.hasDerivWithinAt_left_endpoint hab h.cont h.derivAt hlim

/-- A solution has the prescribed left derivative at the final time when its velocity
along the trajectory converges to the final velocity. -/
theorem hasDerivWithinAt_right {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {v : ℝ → E → E}
    {U : Set E} {a : ℝ} {b : ℝ} {x : ℝ → E} (h : SolvesOn v U a b x) (hab : a < b)
    (hlim : Tendsto (fun t ↦ v t (x t)) (𝓝[<] b) (𝓝 (v b (x b)))) :
    HasDerivWithinAt x (v b (x b)) (Icc a b) b := by
  have hs : Ioo a b ∈ 𝓝[<] b := Ioo_mem_nhdsLT hab
  have hdiff : DifferentiableOn ℝ x (Ioo a b) := fun t ht ↦
    (h.derivAt t ht).differentiableAt.differentiableWithinAt
  have hcont : ContinuousWithinAt x (Ioo a b) b :=
    (h.cont b (right_mem_Icc.2 hab.le)).mono Ioo_subset_Icc_self
  have hlim' : Tendsto (fun t ↦ deriv x t) (𝓝[<] b) (𝓝 (v b (x b))) := by
    refine hlim.congr' ?_
    filter_upwards [hs] with t ht
    exact (h.derivAt t ht).deriv.symm
  exact (hasDerivWithinAt_Iic_of_tendsto_deriv hdiff hcont hs hlim').mono Icc_subset_Iic_self

/-- For a continuous vector field on the time-state domain, a solution has the prescribed
derivative within the closed time interval, including its endpoints. -/
theorem hasDerivWithinAt_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {v : ℝ → E → E}
    {U : Set E} {a : ℝ} {b : ℝ} {x : ℝ → E} (h : SolvesOn v U a b x)
    (hv : ContinuousOn (fun p : ℝ × E ↦ v p.1 p.2) (Icc a b ×ˢ U)) :
    ∀ t ∈ Icc a b, HasDerivWithinAt x (v t (x t)) (Icc a b) t := by
  intro t ht
  have hpath : ContinuousWithinAt (fun s ↦ v s (x s)) (Icc a b) t := by
    have hmaps : MapsTo (fun s ↦ (s, x s)) (Icc a b) (Icc a b ×ˢ U) := fun s hs ↦ ⟨hs, h.mem s hs⟩
    have hf : ContinuousWithinAt (fun s ↦ (s, x s)) (Icc a b) t :=
      continuousWithinAt_id.prodMk (h.cont t ht)
    exact ContinuousWithinAt.comp (f := fun s ↦ (s, x s)) (hv (t, x t) ⟨ht, h.mem t ht⟩) hf hmaps
  rcases lt_or_ge a b with hab | hba
  swap
  · have hfd : HasFDerivWithinAt x
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (v t (x t))) (Icc a b) t :=
      HasFDerivWithinAt.of_subsingleton (Set.subsingleton_Icc_of_ge hba)
    simpa using hfd.hasDerivWithinAt
  rcases eq_or_lt_of_le ht.1 with hta | hta
  · rw [← hta] at hpath ⊢
    have hle : 𝓝[>] a ≤ 𝓝[Icc a b] a := by
      rw [← nhdsWithin_Ioc_eq_nhdsGT hab]
      exact nhdsWithin_mono _ Ioc_subset_Icc_self
    exact h.hasDerivWithinAt_left hab (hpath.tendsto.mono_left hle)
  rcases eq_or_lt_of_le ht.2 with htb | htb
  · rw [htb] at hpath ⊢
    have hle : 𝓝[<] b ≤ 𝓝[Icc a b] b := by
      rw [← nhdsWithin_Ico_eq_nhdsLT hab]
      exact nhdsWithin_mono _ Ico_subset_Icc_self
    exact h.hasDerivWithinAt_right hab (hpath.tendsto.mono_left hle)
  · exact (h.derivAt t ⟨hta, htb⟩).hasDerivWithinAt

/-- Solutions with the same initial value agree throughout the closed interval when the
vector field has a common Lipschitz constant on a set containing both interior trajectories. -/
theorem unique {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {v : ℝ → E → E} {U : Set E}
    {a : ℝ} {b : ℝ} {x : ℝ → E} {y : ℝ → E} {K : NNReal} {S : Set E}
    (hvS : ∀ t ∈ Ioo a b, LipschitzOnWith K (v t) S)
    (hx : SolvesOn v U a b x) (hy : SolvesOn v U a b y)
    (hxS : ∀ t ∈ Ioo a b, x t ∈ S) (hyS : ∀ t ∈ Ioo a b, y t ∈ S) (h0 : x a = y a) :
    EqOn x y (Icc a b) :=
  BoussinesqBlowup.Kit.ode_unique_of_eq_left (s := fun _ ↦ S) hvS hx.cont hy.cont hx.derivAt
    hy.derivAt hxS hyS h0

/-- A solution of a smooth vector field is smooth on its closed time interval. -/
theorem contDiffOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {v : ℝ → E → E} {U : Set E}
    {a : ℝ} {b : ℝ} {x : ℝ → E} (h : SolvesOn v U a b x)
    (hv : ContDiffOn ℝ ∞ (fun p : ℝ × E ↦ v p.1 p.2) (Icc a b ×ˢ U)) :
    ContDiffOn ℝ ∞ x (Icc a b) := by
  have hY := h.hasDerivWithinAt_Icc hv.continuousOn
  rcases lt_or_ge a b with hab | hba
  swap
  · intro t ht
    rw [(Set.subsingleton_Icc_of_ge hba).eq_singleton_of_mem ht]
    exact contDiffWithinAt_singleton
  have hU : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  have hmaps : MapsTo (fun t ↦ (t, x t)) (Icc a b) (Icc a b ×ˢ U) :=
    fun t ht ↦ ⟨ht, h.mem t ht⟩
  suffices hn : ∀ n : ℕ, ContDiffOn ℝ n x (Icc a b) from contDiffOn_infty.2 hn
  intro n
  induction n with
  | zero =>
    rw [show ((0 : ℕ) : WithTop ℕ∞) = 0 from rfl, contDiffOn_zero]
    exact fun t ht ↦ (hY t ht).continuousWithinAt
  | succ n ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_derivWithin hU]
    refine ⟨fun t ht ↦ (hY t ht).differentiableWithinAt, fun hh ↦ absurd hh (by simp), ?_⟩
    have hrhs : ContDiffOn ℝ n (fun t ↦ v t (x t)) (Icc a b) :=
      (hv.of_le (by exact_mod_cast le_top)).comp (contDiffOn_id.prodMk ih) hmaps
    exact hrhs.congr (fun t ht ↦ (hY t ht).derivWithin (hU t ht))

/-- Solutions on adjacent closed intervals glue to a solution when they agree at the common
endpoint and the vector field is continuous on the combined time-state domain. -/
theorem append {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {v : ℝ → E → E} {U : Set E}
    {a : ℝ} {b : ℝ} {c : ℝ} {x : ℝ → E} {y : ℝ → E} (hx : SolvesOn v U a b x)
    (hy : SolvesOn v U b c y) (hab : a ≤ b) (hbc : b ≤ c)
    (hmatch : x b = y b) (hv : ContinuousOn (fun p : ℝ × E ↦ v p.1 p.2) (Icc a c ×ˢ U)) :
    SolvesOn v U a c (fun t ↦ if t ≤ b then x t else y t) := by
  classical
  set g : ℝ → E := fun t ↦ if t ≤ b then x t else y t with hg
  have hgx : EqOn g x (Icc a b) := fun t ht ↦ by simp [hg, ht.2]
  have hgy : EqOn g y (Icc b c) := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.1 with hh | hh
    · simp [hg, ← hh, hmatch]
    · simp [hg, not_le.2 hh]
  have hX := hx.hasDerivWithinAt_Icc (hv.mono (Set.prod_mono (Icc_subset_Icc le_rfl hbc) le_rfl))
  have hYd := hy.hasDerivWithinAt_Icc (hv.mono (Set.prod_mono (Icc_subset_Icc hab le_rfl) le_rfl))
  have hG : ∀ t ∈ Icc a c, HasDerivWithinAt g (v t (g t)) (Icc a c) t := by
    intro t ht
    rcases lt_trichotomy t b with htb | htb | htb
    · have htm : t ∈ Icc a b := ⟨ht.1, htb.le⟩
      have h1 : HasDerivWithinAt g (v t (g t)) (Icc a b) t := by
        rw [hgx htm]; exact (hX t htm).congr (fun s hs ↦ hgx hs) (hgx htm)
      have h2 : HasDerivWithinAt g (v t (g t)) (Icc a b ∩ Iio b) t := h1.mono inter_subset_left
      have hset : Icc a b ∩ Iio b = Icc a c ∩ Iio b := by
        ext s; constructor
        · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨⟨h1, (le_of_lt h3).trans hbc⟩, h3⟩
        · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨⟨h1, le_of_lt h3⟩, h3⟩
      rw [hset] at h2
      exact (hasDerivWithinAt_inter (Iio_mem_nhds htb)).1 h2
    · subst htb
      have h1 : HasDerivWithinAt g (v t (g t)) (Icc a t) t := by
        rw [hgx ⟨hab, le_rfl⟩]
        exact (hX t ⟨hab, le_rfl⟩).congr (fun s hs ↦ hgx hs) (hgx ⟨hab, le_rfl⟩)
      have h2 : HasDerivWithinAt g (v t (g t)) (Icc t c) t := by
        rw [hgy ⟨le_rfl, hbc⟩]
        exact (hYd t ⟨le_rfl, hbc⟩).congr (fun s hs ↦ hgy hs) (hgy ⟨le_rfl, hbc⟩)
      have := h1.union h2
      rwa [Icc_union_Icc_eq_Icc hab hbc] at this
    · have htm : t ∈ Icc b c := ⟨htb.le, ht.2⟩
      have h1 : HasDerivWithinAt g (v t (g t)) (Icc b c) t := by
        rw [hgy htm]; exact (hYd t htm).congr (fun s hs ↦ hgy hs) (hgy htm)
      have h2 : HasDerivWithinAt g (v t (g t)) (Icc b c ∩ Ioi b) t := h1.mono inter_subset_left
      have hset : Icc b c ∩ Ioi b = Icc a c ∩ Ioi b := by
        ext s; constructor
        · rintro ⟨⟨_, h2⟩, h3⟩; exact ⟨⟨hab.trans (le_of_lt h3), h2⟩, h3⟩
        · rintro ⟨⟨_, h2⟩, h3⟩; exact ⟨⟨le_of_lt h3, h2⟩, h3⟩
      rw [hset] at h2
      exact (hasDerivWithinAt_inter (Ioi_mem_nhds htb)).1 h2
  refine ⟨fun t ht ↦ (hG t ht).continuousWithinAt, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · exact (hG t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  · rcases le_or_gt t b with htb | htb
    · rw [hgx ⟨ht.1, htb⟩]; exact hx.mem t ⟨ht.1, htb⟩
    · rw [hgy ⟨htb.le, ht.2⟩]; exact hy.mem t ⟨htb.le, ht.2⟩

end SolvesOn

end ODE
end AffineCore
