/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import PDE.Analysis.Evolution.ODE.FiniteContinuation
public import PDE.Analysis.ODE.Flow.Estimates
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import CAS.Continuum.Interval.Inclusion.Elementary
import CAS.ExactTactic
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.ODE.ExistUnique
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
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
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

/-!
# Ordinary differential equations

Existence, uniqueness and comparison for `x' = v(t, x)` with a field that is Lipschitz in `x`.
`ode_exists_global` solves the equation on a whole interval `[a, b]` under an a priori bound: every
solution from `x₀` stays in a set `S₀` whose `R`-neighbourhood lies in the set `S` where the field
is Lipschitz and bounded by `L`. The proof glues Picard steps of the fixed length `R / (L + 1)`.
`ode_unique_of_eq_left` gives uniqueness from the left endpoint with derivatives only on the open
interval, `dist_le_of_fields` compares solutions of two fields by Grönwall's bound, and
`scalar_comparison` keeps a subsolution below a supersolution of a scalar equation.
-/

public section

noncomputable section
open Real Set Metric

namespace BoussinesqBlowup.Kit

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Uniqueness from the left endpoint: two solutions of `x' = v(t, x)` on `(a, b)`, continuous on
`[a, b]`, staying in sets `s t` on which `v t` is `K`-Lipschitz and equal at `a`, agree on
`[a, b]`. Only derivatives on the open interval are needed. -/
theorem ode_unique_of_eq_left {v : ℝ → E → E} {s : ℝ → Set E} {K : NNReal} {f g : ℝ → E} {a b : ℝ}
    (hv : ∀ t ∈ Ioo a b, LipschitzOnWith K (v t) (s t))
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hf' : ∀ t ∈ Ioo a b, HasDerivAt f (v t (f t)) t)
    (hg' : ∀ t ∈ Ioo a b, HasDerivAt g (v t (g t)) t)
    (hfs : ∀ t ∈ Ioo a b, f t ∈ s t) (hgs : ∀ t ∈ Ioo a b, g t ∈ s t) (ha : f a = g a) :
    EqOn f g (Icc a b) := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with h | h
  · rw [← h]; exact ha
  have hab : a ∈ Icc a b := ⟨le_rfl, ht.1.trans ht.2⟩
  have key : ∀ τ ∈ Ioo a t, dist (f t) (g t) ≤ dist (f τ) (g τ) * Real.exp (K * (t - τ)) := by
    intro τ hτ
    have hsub : Icc τ t ⊆ Icc a b := Icc_subset_Icc hτ.1.le ht.2
    have hsub' : Ico τ t ⊆ Ioo a b := fun x hx ↦ ⟨hτ.1.trans_le hx.1, hx.2.trans_le ht.2⟩
    exact dist_le_of_trajectories_ODE_of_mem (fun x hx ↦ hv x (hsub' hx)) (hf.mono hsub)
      (fun x hx ↦ (hf' x (hsub' hx)).hasDerivWithinAt) (fun x hx ↦ hfs x (hsub' hx)) (hg.mono hsub)
      (fun x hx ↦ (hg' x (hsub' hx)).hasDerivWithinAt) (fun x hx ↦ hgs x (hsub' hx)) le_rfl t
      ⟨hτ.2.le, le_rfl⟩
  have hcont : ContinuousWithinAt (fun τ ↦ dist (f τ) (g τ) * Real.exp (K * (t - τ))) (Icc a b) a :=
    ((hf a hab).dist (hg a hab)).mul
      (by fun_prop : Continuous fun τ : ℝ ↦ Real.exp (K * (t - τ))).continuousWithinAt
  have hlim : Filter.Tendsto (fun τ ↦ dist (f τ) (g τ) * Real.exp (K * (t - τ)))
      (nhdsWithin a (Ioo a t)) (nhds 0) := by
    have h2 := hcont.tendsto
    simp only [ha, dist_self, zero_mul] at h2
    exact h2.mono_left (nhdsWithin_mono _ (fun x hx ↦ ⟨le_of_lt hx.1, hx.2.le.trans ht.2⟩))
  have : (nhdsWithin a (Ioo a t)).NeBot := left_nhdsWithin_Ioo_neBot h
  have hev : ∀ᶠ τ in nhdsWithin a (Ioo a t),
      dist (f t) (g t) ≤ dist (f τ) (g τ) * Real.exp (K * (t - τ)) :=
    eventually_nhdsWithin_of_forall key
  have hle : dist (f t) (g t) ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds hlim hev
  exact dist_le_zero.1 hle

/-- Grönwall comparison of solutions of two fields: if `f` solves `x' = v(t, x)` with `v t`
`K`-Lipschitz on `s t`, `g` solves `x' = w(t, x)`, and `|v - w| ≤ δ` along `g`, then
`dist (f t) (g t)` is at most `gronwallBound (dist (f a) (g a)) K δ (t - a)` on `[a, b]`. -/
theorem dist_le_of_fields {v w : ℝ → E → E} {s : ℝ → Set E} {K : NNReal} {δ : ℝ}
    {f g : ℝ → E} {a b : ℝ}
    (hv : ∀ t ∈ Ioo a b, LipschitzOnWith K (v t) (s t))
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hf' : ∀ t ∈ Ioo a b, HasDerivAt f (v t (f t)) t)
    (hg' : ∀ t ∈ Ioo a b, HasDerivAt g (w t (g t)) t)
    (hfs : ∀ t ∈ Ioo a b, f t ∈ s t) (hgs : ∀ t ∈ Ioo a b, g t ∈ s t)
    (hvw : ∀ t ∈ Ioo a b, ‖v t (g t) - w t (g t)‖ ≤ δ) :
    ∀ t ∈ Icc a b, dist (f t) (g t) ≤ gronwallBound (dist (f a) (g a)) K δ (t - a) := by
  have hGB : Continuous (fun p : ℝ × ℝ ↦ gronwallBound p.1 K δ p.2) := by
    by_cases hK : (K : ℝ) = 0
    · simp only [hK, gronwallBound_K0]; fun_prop
    · simp only [gronwallBound_of_K_ne_0 hK]; fun_prop
  intro t ht
  rcases eq_or_lt_of_le ht.1 with h | h
  · rw [← h, sub_self, gronwallBound_x0]
  have hab : a ∈ Icc a b := ⟨le_rfl, ht.1.trans ht.2⟩
  have key : ∀ τ ∈ Ioo a t,
      dist (f t) (g t) ≤ gronwallBound (dist (f τ) (g τ)) K δ (t - τ) := by
    intro τ hτ
    have hsub : Icc τ t ⊆ Icc a b := Icc_subset_Icc hτ.1.le ht.2
    have hsub' : Ico τ t ⊆ Ioo a b := fun x hx ↦ ⟨hτ.1.trans_le hx.1, hx.2.trans_le ht.2⟩
    have := dist_le_of_approx_trajectories_ODE_of_mem (v := v) (s := s) (K := K)
      (f' := fun x ↦ v x (f x)) (g' := fun x ↦ w x (g x)) (εf := 0) (εg := δ)
      (fun x hx ↦ hv x (hsub' hx)) (hf.mono hsub)
      (fun x hx ↦ (hf' x (hsub' hx)).hasDerivWithinAt) (fun x _ ↦ by simp)
      (fun x hx ↦ hfs x (hsub' hx)) (hg.mono hsub)
      (fun x hx ↦ (hg' x (hsub' hx)).hasDerivWithinAt)
      (fun x hx ↦ by rw [dist_eq_norm, ← norm_neg, neg_sub]; exact hvw x (hsub' hx))
      (fun x hx ↦ hgs x (hsub' hx)) le_rfl t ⟨hτ.2.le, le_rfl⟩
    simpa using this
  have hcont : ContinuousWithinAt (fun τ ↦ gronwallBound (dist (f τ) (g τ)) K δ (t - τ))
      (Icc a b) a := by
    have h0 : Filter.Tendsto (fun τ ↦ dist (f τ) (g τ)) (nhdsWithin a (Icc a b))
        (nhds (dist (f a) (g a))) :=
      Filter.Tendsto.dist (hf a hab) (hg a hab)
    have h0' : Filter.Tendsto (fun τ : ℝ ↦ t - τ) (nhdsWithin a (Icc a b)) (nhds (t - a)) :=
      ((by fun_prop : Continuous (fun τ : ℝ ↦ t - τ)).tendsto a).mono_left nhdsWithin_le_nhds
    have h1 : ContinuousWithinAt (fun τ ↦ (dist (f τ) (g τ), t - τ)) (Icc a b) a :=
      h0.prodMk_nhds h0'
    exact hGB.continuousAt.comp_continuousWithinAt h1
  have hlim : Filter.Tendsto (fun τ ↦ gronwallBound (dist (f τ) (g τ)) K δ (t - τ))
      (nhdsWithin a (Ioo a t)) (nhds (gronwallBound (dist (f a) (g a)) K δ (t - a))) :=
    hcont.tendsto.mono_left (nhdsWithin_mono _ (fun x hx ↦ ⟨le_of_lt hx.1, hx.2.le.trans ht.2⟩))
  have : (nhdsWithin a (Ioo a t)).NeBot := left_nhdsWithin_Ioo_neBot h
  exact le_of_tendsto_of_tendsto tendsto_const_nhds hlim (eventually_nhdsWithin_of_forall key)

/-- One Picard step of `ode_exists_global`: from a point `x` at time `c` whose closed `R`-ball lies
in `S`, there is a solution on `[c, min (c + R / (L + 1)) b]`. -/
private theorem ode_exists_global_step_aux [CompleteSpace E] {v : ℝ → E → E}
    {S : Set E} {K L : NNReal}
    {R a b c : ℝ} {x : E} (hR : 0 < R) (hc : c ∈ Icc a b) (hxS : closedBall x R ⊆ S)
    (hlip : ∀ t ∈ Icc a b, LipschitzOnWith K (v t) S)
    (hcont : ∀ y ∈ S, ContinuousOn (fun t ↦ v t y) (Icc a b))
    (hbdd : ∀ t ∈ Icc a b, ∀ y ∈ S, ‖v t y‖ ≤ L) :
    ∃ α : ℝ → E, α c = x ∧ ∀ t ∈ Icc c (min (c + R / (L + 1)) b),
      HasDerivWithinAt α (v t (α t)) (Icc c (min (c + R / (L + 1)) b)) t := by
  have hL : (0 : ℝ) ≤ L := L.coe_nonneg
  have hh : 0 ≤ R / (L + 1) := by positivity
  have hcc' : c ≤ min (c + R / (L + 1)) b := le_min (by linarith) hc.2
  have hsub : Icc c (min (c + R / (L + 1)) b) ⊆ Icc a b := Icc_subset_Icc hc.1 (min_le_right _ _)
  have hxS' : closedBall x ((⟨R, hR.le⟩ : NNReal) : ℝ) ⊆ S := by simpa using hxS
  have hPL : IsPicardLindelof v
      (⟨c, ⟨le_rfl, hcc'⟩⟩ : Icc c (min (c + R / (L + 1)) b)) x ⟨R, hR.le⟩ 0 L K :=
    { lipschitzOnWith := fun t ht ↦ (hlip t (hsub ht)).mono hxS'
      continuousOn := fun y hy ↦ (hcont y (hxS' hy)).mono hsub
      norm_le := fun t ht y hy ↦ hbdd t (hsub ht) y (hxS' hy)
      mul_max_le := by
        simp only [NNReal.coe_zero, sub_zero, sub_self]
        have h1 : min (c + R / (L + 1)) b - c ≤ R / (L + 1) := by grind
        have h2 : max (min (c + R / (L + 1)) b - c) 0 ≤ R / (L + 1) := max_le h1 hh
        calc (L : ℝ) * max (min (c + R / (↑L + 1)) b - c) 0 ≤ L * (R / (L + 1)) :=
              mul_le_mul_of_nonneg_left h2 hL
          _ ≤ R := by
              rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith [hR.le] }
  obtain ⟨α, hα0, hα⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  exact ⟨α, hα0, hα⟩

/-- Gluing for `ode_exists_global`: a solution on `[a, c]` and a solution on `[c, c']` that meet at
`c` combine into one solution on `[a, c']` that agrees with the first on `[a, c]`. -/
private theorem ode_exists_global_glue_aux {v : ℝ → E → E} {f α : ℝ → E} {a c c' : ℝ} (hac : a ≤ c)
    (hcc' : c ≤ c') (hf : ∀ t ∈ Icc a c, HasDerivWithinAt f (v t (f t)) (Icc a c) t)
    (hα : ∀ t ∈ Icc c c', HasDerivWithinAt α (v t (α t)) (Icc c c') t) (hfc : f c = α c) :
    ∃ g : ℝ → E, EqOn g f (Icc a c) ∧
    ∀ t ∈ Icc a c', HasDerivWithinAt g (v t (g t)) (Icc a c') t := by
  obtain ⟨g, hgf, -, hg⟩ := PDE.Analysis.Evolution.glue_ode_solution_Icc v hac hcc' f α hfc hf hα
  exact ⟨g, hgf, hg⟩

/-- Global existence under an a priori bound: if `v t` is `K`-Lipschitz and bounded by `L` on `S`,
continuous in `t`, and every solution from `x₀` stays in a set `S₀` whose closed `R`-balls lie in
`S`, then a solution from `x₀` exists on all of `[a, b]` and stays in `S₀`. -/
theorem ode_exists_global [CompleteSpace E] {v : ℝ → E → E} {S S₀ : Set E}
    {K L : NNReal} {R a b : ℝ}
    {x₀ : E} (hab : a ≤ b) (hR : 0 < R) (hS₀ : ∀ x ∈ S₀, closedBall x R ⊆ S)
    (hlip : ∀ t ∈ Icc a b, LipschitzOnWith K (v t) S)
    (hcont : ∀ x ∈ S, ContinuousOn (fun t ↦ v t x) (Icc a b))
    (hbdd : ∀ t ∈ Icc a b, ∀ x ∈ S, ‖v t x‖ ≤ L)
    (hapriori : ∀ c ∈ Icc a b, ∀ f : ℝ → E, f a = x₀ → ContinuousOn f (Icc a c) →
      (∀ t ∈ Ioo a c, HasDerivAt f (v t (f t)) t) → ∀ t ∈ Icc a c, f t ∈ S₀) :
    ∃ f : ℝ → E, f a = x₀ ∧ ContinuousOn f (Icc a b) ∧ (∀ t ∈ Ioo a b, HasDerivAt f (v t (f t)) t) ∧
      ∀ t ∈ Icc a b, f t ∈ S₀ := by
  set h := R / ((L : ℝ) + 1) with hh
  have hpos : 0 < h := by positivity
  have claim : ∀ n : ℕ, ∃ f : ℝ → E, f a = x₀ ∧
      ∀ t ∈ Icc a (min (a + n * h) b),
        HasDerivWithinAt f (v t (f t)) (Icc a (min (a + n * h) b)) t := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun _ ↦ x₀, rfl, ?_⟩
      intro t ht
      have hmin : min (a + ((0 : ℕ):ℝ) * h) b = a := by simp [hab]
      rw [hmin] at ht ⊢
      have hta : t = a := le_antisymm ht.2 ht.1
      subst hta
      rw [Icc_self]
      exact HasFDerivWithinAt.singleton
    | succ n ih =>
      obtain ⟨f, hfa, hf⟩ := ih
      have hc_mem : min (a + n * h) b ∈ Icc a b :=
        ⟨le_min (by nlinarith [hpos.le, (n.cast_nonneg : (0 : ℝ) ≤ n)]) hab, min_le_right _ _⟩
      have hcontf : ContinuousOn f (Icc a (min (a + n * h) b)) :=
        fun t ht ↦ (hf t ht).continuousWithinAt
      have hderf : ∀ t ∈ Ioo a (min (a + n * h) b), HasDerivAt f (v t (f t)) t :=
        fun t ht ↦ (hf t ⟨ht.1.le, ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
      have hfcS : f (min (a + n * h) b) ∈ S₀ :=
        hapriori _ hc_mem f hfa hcontf hderf _ ⟨hc_mem.1, le_rfl⟩
      obtain ⟨α, hαc, hα⟩ := ode_exists_global_step_aux (v := v) (K := K) hR hc_mem (hS₀ _ hfcS)
        hlip hcont hbdd
      have hc' : min (min (a + n * h) b + R / (L + 1)) b = min (a + ((n+1 : ℕ):ℝ) * h) b := by
        rw [← hh]; push_cast
        rcases le_total (a + n * h) b with h1 | h1
        · rw [min_eq_left h1]; ring_nf
        · rw [min_eq_right h1, min_eq_right (by linarith), min_eq_right (by nlinarith [hpos.le])]
      rw [hc'] at hα
      have hcc' : min (a + n * h) b ≤ min (a + ((n+1 : ℕ):ℝ) * h) b := by
        rw [← hc']; exact le_min (by linarith [hpos.le]) hc_mem.2
      obtain ⟨g, hgf, hg⟩ := ode_exists_global_glue_aux (v := v) hc_mem.1 hcc' hf hα hαc.symm
      exact ⟨g, by rw [hgf ⟨le_rfl, hc_mem.1⟩, hfa], hg⟩
  obtain ⟨n, hn⟩ := exists_nat_ge ((b - a) / h)
  have hnb : b ≤ a + n * h := by rw [div_le_iff₀ hpos] at hn; linarith
  obtain ⟨f, hfa, hf⟩ := claim n
  rw [min_eq_right hnb] at hf
  have hcontf : ContinuousOn f (Icc a b) := fun t ht ↦ (hf t ht).continuousWithinAt
  have hderf : ∀ t ∈ Ioo a b, HasDerivAt f (v t (f t)) t :=
    fun t ht ↦ (hf t ⟨ht.1.le, ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  exact ⟨f, hfa, hcontf, hderf, hapriori b ⟨hab, le_rfl⟩ f hfa hcontf hderf⟩

/-- The barrier step of `scalar_comparison`: a continuous `P` with `P a ≤ 0` whose derivative is
nonpositive wherever `0 < P < ε` stays nonpositive on `[a, b]`. -/
theorem scalar_comparison_barrier_aux {P P' : ℝ → ℝ} {a b ε : ℝ} (hε : 0 < ε)
    (hPc : ContinuousOn P (Icc a b)) (ha : P a ≤ 0)
    (hP : ∀ t ∈ Ioo a b, 0 < P t → P t < ε → HasDerivAt P (P' t) t ∧ P' t ≤ 0) :
    ∀ t ∈ Icc a b, P t ≤ 0 := by
  intro t₁ ht₁
  by_contra hpos
  push Not at hpos
  set S : Set ℝ := Icc a t₁ ∩ P ⁻¹' (Iic 0)
  have hSc : IsClosed S :=
    (hPc.mono (Icc_subset_Icc_right ht₁.2)).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have haS : a ∈ S := ⟨⟨le_rfl, ht₁.1⟩, ha⟩
  have hSne : S.Nonempty := ⟨a, haS⟩
  have hSbdd : BddAbove S := ⟨t₁, fun s hs ↦ hs.1.2⟩
  set t₀ := sSup S
  have ht₀S : t₀ ∈ S := hSc.csSup_mem hSne hSbdd
  have hat₀ : a ≤ t₀ := ht₀S.1.1
  have ht₀t₁ : t₀ ≤ t₁ := ht₀S.1.2
  have hPt₀ : P t₀ ≤ 0 := ht₀S.2
  have hlt : t₀ < t₁ := lt_of_le_of_ne ht₀t₁ (fun h ↦ by rw [h] at hPt₀; linarith)
  have hposI : ∀ s, t₀ < s → s ≤ t₁ → 0 < P s := by
    intro s hs1 hs2
    by_contra hle
    push Not at hle
    have hsS : s ∈ S := ⟨⟨hat₀.trans hs1.le, hs2⟩, hle⟩
    exact absurd (le_csSup hSbdd hsS) (not_le.2 hs1)
  have ht₀ab : t₀ ∈ Icc a b := ⟨hat₀, ht₀t₁.trans ht₁.2⟩
  have hev : {s | P s < ε} ∈ nhdsWithin t₀ (Icc a b) :=
    hPc t₀ ht₀ab (Iio_mem_nhds (lt_of_le_of_lt hPt₀ hε))
  rcases Metric.mem_nhdsWithin_iff.1 hev with ⟨δ, hδ, hδP⟩
  set t₂ := min t₁ (t₀ + δ / 2)
  have ht₀t₂ : t₀ < t₂ := lt_min hlt (by linarith)
  have ht₂t₁ : t₂ ≤ t₁ := min_le_left _ _
  have ht₂δ : t₂ ≤ t₀ + δ / 2 := min_le_right _ _
  have hPε : ∀ s ∈ Icc t₀ t₂, P s < ε := by
    intro s hs
    apply hδP
    refine ⟨?_, hat₀.trans hs.1, (hs.2.trans ht₂t₁).trans ht₁.2⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hs.1, hs.2]
  have hder : ∀ s ∈ Ioo t₀ t₂, HasDerivAt P (P' s) s ∧ P' s ≤ 0 := fun s hs ↦
    hP s ⟨lt_of_le_of_lt hat₀ hs.1, lt_of_lt_of_le hs.2 (ht₂t₁.trans ht₁.2)⟩
      (hposI s hs.1 (hs.2.le.trans ht₂t₁)) (hPε s ⟨hs.1.le, hs.2.le⟩)
  have hanti : AntitoneOn P (Icc t₀ t₂) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact hPc.mono (Icc_subset_Icc hat₀ (ht₂t₁.trans ht₁.2))
    · rw [interior_Icc]; exact fun s hs ↦ (hder s hs).1.differentiableAt.differentiableWithinAt
    · rw [interior_Icc]; intro s hs; rw [(hder s hs).1.deriv]; exact (hder s hs).2
  have h1 : P t₂ ≤ P t₀ := hanti (left_mem_Icc.2 ht₀t₂.le) (right_mem_Icc.2 ht₀t₂.le) ht₀t₂.le
  have h2 : 0 < P t₂ := hposI t₂ ht₀t₂ ht₂t₁
  linarith

/-- The comparison principle: if `u' ≤ f(t, u)` and `f(t, w) ≤ w'` on `(a, b)` with `f t`
`K`-Lipschitz on a set containing both curves, and `u a ≤ w a`, then `u ≤ w` on `[a, b]`. -/
theorem scalar_comparison {f : ℝ → ℝ → ℝ} {u w u' w' : ℝ → ℝ} {a b : ℝ} {K : NNReal} {U : Set ℝ}
    (hf : ∀ t ∈ Ioo a b, LipschitzOnWith K (f t) U) (huU : ∀ t ∈ Ioo a b, u t ∈ U)
    (hwU : ∀ t ∈ Ioo a b, w t ∈ U) (huc : ContinuousOn u (Icc a b)) (hwc : ContinuousOn w (Icc a b))
    (hu : ∀ t ∈ Ioo a b, HasDerivAt u (u' t) t) (hw : ∀ t ∈ Ioo a b, HasDerivAt w (w' t) t)
    (hsub : ∀ t ∈ Ioo a b, u' t ≤ f t (u t)) (hsuper : ∀ t ∈ Ioo a b, f t (w t) ≤ w' t)
    (h0 : u a ≤ w a) :
    ∀ t ∈ Icc a b, u t ≤ w t := by
  intro t ht
  have hQc : ContinuousOn (fun s ↦ Real.exp (-(K : ℝ) * s) * (u s - w s)) (Icc a b) :=
    (by fun_prop : Continuous fun s : ℝ ↦ Real.exp (-(K : ℝ) * s)).continuousOn.mul (huc.sub hwc)
  have hQa : Real.exp (-(K : ℝ) * a) * (u a - w a) ≤ 0 :=
    mul_nonpos_iff.2 (Or.inl ⟨(Real.exp_pos _).le, by linarith⟩)
  have hQ : ∀ s ∈ Ioo a b, 0 < Real.exp (-(K : ℝ) * s) * (u s - w s) →
      Real.exp (-(K : ℝ) * s) * (u s - w s) < 1 →
      HasDerivAt (fun s ↦ Real.exp (-(K : ℝ) * s) * (u s - w s))
        (Real.exp (-(K : ℝ) * s) * ((u' s - w' s) - K * (u s - w s))) s ∧
      Real.exp (-(K : ℝ) * s) * ((u' s - w' s) - K * (u s - w s)) ≤ 0 := by
    intro s hs hpos _
    have hexp : 0 < Real.exp (-(K : ℝ) * s) := Real.exp_pos _
    have hD : 0 < u s - w s := (mul_pos_iff_of_pos_left hexp).1 hpos
    constructor
    · have h1 : HasDerivAt (fun s ↦ Real.exp (-(K : ℝ) * s))
          (Real.exp (-(K : ℝ) * s) * (-(K : ℝ))) s := by
        cas
      have h2 := (h1.mul ((hu s hs).sub (hw s hs))).congr_deriv
        (show _ = Real.exp (-(K : ℝ) * s) * ((u' s - w' s) - K * (u s - w s)) by
          simp only [Pi.sub_apply]; ring)
      exact h2
    · have hlip := (hf s hs).dist_le_mul (u s) (huU s hs) (w s) (hwU s hs)
      rw [Real.dist_eq, Real.dist_eq, abs_of_pos hD] at hlip
      have h3 : f s (u s) - f s (w s) ≤ K * (u s - w s) := le_trans (le_abs_self _) hlip
      have h4 : u' s - w' s - K * (u s - w s) ≤ 0 := by linarith [hsub s hs, hsuper s hs]
      exact mul_nonpos_iff.2 (Or.inl ⟨hexp.le, h4⟩)
  have hQt := scalar_comparison_barrier_aux one_pos hQc hQa hQ t ht
  have hexp : 0 < Real.exp (-(K : ℝ) * t) := Real.exp_pos _
  by_contra h
  push Not at h
  have := mul_pos hexp (sub_pos.2 h)
  linarith

/-- A trapping region: if `|x a| ≤ η` and `x x' ≤ 0` whenever `η < |x| < η + ε`, then `|x| ≤ η` on
all of `[a, b]`. -/
theorem abs_le_of_trap {x x' : ℝ → ℝ} {a b η ε : ℝ} (hη : 0 ≤ η) (hε : 0 < ε)
    (hxc : ContinuousOn x (Icc a b)) (hx : ∀ t ∈ Ioo a b, HasDerivAt x (x' t) t) (ha : |x a| ≤ η)
    (hshell : ∀ t ∈ Ioo a b, η < |x t| → |x t| < η + ε → x t * x' t ≤ 0) :
    ∀ t ∈ Icc a b, |x t| ≤ η := by
  have hε2 : 0 < ε ^ 2 := by positivity
  have hPc : ContinuousOn (fun s ↦ x s * x s - η ^ 2) (Icc a b) :=
    (hxc.mul hxc).sub continuousOn_const
  have hPa : x a * x a - η ^ 2 ≤ 0 := by
    have h1 := sq_le_sq' (abs_le.1 ha).1 (abs_le.1 ha).2
    rw [sq, sq] at h1
    linarith
  have hP : ∀ t ∈ Ioo a b, 0 < x t * x t - η ^ 2 → x t * x t - η ^ 2 < ε ^ 2 →
      HasDerivAt (fun s ↦ x s * x s - η ^ 2) (x' t * x t + x t * x' t) t ∧
        x' t * x t + x t * x' t ≤ 0 := by
    intro t ht h1 h2
    refine ⟨((hx t ht).mul (hx t ht)).sub_const (η ^ 2), ?_⟩
    have hlo : η < |x t| := by
      by_contra hle
      push Not at hle
      have h3 := sq_le_sq' (abs_le.1 hle).1 (abs_le.1 hle).2
      rw [sq, sq] at h3
      linarith
    have hhi : |x t| < η + ε := by
      refine abs_lt_of_sq_lt_sq ?_ (by linarith)
      nlinarith
    have h4 := hshell t ht hlo hhi
    linarith
  intro t ht
  have h5 := scalar_comparison_barrier_aux hε2 hPc hPa hP t ht
  refine abs_le_of_sq_le_sq ?_ hη
  rw [sq, sq]
  linarith

/-- A solution on `(a, b)`, continuous on `[a, b]`, has the derivative `v(a, x a)` within `[a, b]`
at the left endpoint when `v(t, x t)` tends to `v(a, x a)` as `t` decreases to `a`. -/
theorem hasDerivWithinAt_left_endpoint {v : ℝ → E → E} {x : ℝ → E} {a b : ℝ} (hab : a < b)
    (hxc : ContinuousOn x (Icc a b)) (hx : ∀ t ∈ Ioo a b, HasDerivAt x (v t (x t)) t)
    (hlim : Filter.Tendsto (fun t ↦ v t (x t)) (nhdsWithin a (Ioi a)) (nhds (v a (x a)))) :
    HasDerivWithinAt x (v a (x a)) (Icc a b) a := by
  have hs : Ioo a b ∈ nhdsWithin a (Ioi a) := Ioo_mem_nhdsGT hab
  have hdiff : DifferentiableOn ℝ x (Ioo a b) := fun t ht ↦
    (hx t ht).differentiableAt.differentiableWithinAt
  have hcont : ContinuousWithinAt x (Ioo a b) a :=
    (hxc a (left_mem_Icc.2 hab.le)).mono Ioo_subset_Icc_self
  have hlim' : Filter.Tendsto (fun t ↦ deriv x t) (nhdsWithin a (Ioi a)) (nhds (v a (x a))) := by
    refine hlim.congr' ?_
    filter_upwards [hs] with t ht
    exact (hx t ht).deriv.symm
  exact (hasDerivWithinAt_Ici_of_tendsto_deriv hdiff hcont hs hlim').mono Icc_subset_Ici_self

open scoped ContDiff in
/-- Iterated derivatives within `[a, b]` commute with a continuous linear map: for `f` smooth on
`[a, b]`, the `k`-th derivative of `L ∘ f` is `L` applied to the `k`-th derivative of `f`. -/
theorem iteratedDerivWithin_comp_left_Icc {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (L : V →L[ℝ] W) {f : ℝ → V} {a b : ℝ} (hab : a < b)
    (hf : ContDiffOn ℝ ∞ f (Icc a b)) (k : ℕ) {t : ℝ} (ht : t ∈ Icc a b) :
    iteratedDerivWithin k (fun s ↦ L (f s)) (Icc a b) t =
      L (iteratedDerivWithin k f (Icc a b) t) := by
  have hcomp : (fun s ↦ L (f s)) = L ∘ f := rfl
  rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDerivWithin_eq_iteratedFDerivWithin,
    hcomp, L.iteratedFDerivWithin_comp_left (hf t ht) (uniqueDiffOn_Icc hab) ht
      (by exact_mod_cast le_top)]
  rfl

end BoussinesqBlowup.Kit
