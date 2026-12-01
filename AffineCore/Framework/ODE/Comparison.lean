/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Kit.ODE
import AffineCore.Framework.ODE.Solution
import CAS.Continuum.Interval.Inclusion.Elementary
import CAS.ExactTactic
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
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
import Mathlib.Order.CompletePartialOrder
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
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
import Mathlib.Topology.Sheaves.Init

/-!
# Comparison and invariance for the amplitude pair

Scalar comparison arguments for the stage equations. A layer's amplitudes satisfy `Θ' = a Ω`,
`Ω' = b Θ`, and the slope `u = Ω / Θ` then solves the Riccati equation `u' = b - a u²`, whose stable
equilibrium is `u* = sqrt (b / a)`.

`riccati_tracking` keeps `u / u*` in `[1 - μ, 1 + μ]` when `u*` moves slowly against the restoring
rate `a u*`, `quadrant_invariant` and `quadrant_invariant_neg` keep a negative pair negative and
decreasing while `a > 0` and `b ≥ 0`, `trap_Icc` is the barrier argument for an interval, and
`inv_le_of_deriv_ge_neg_sq` bounds `1 / v` for `v' ≥ -κ v²`.
-/

public section

noncomputable section

open Set Filter Topology

namespace AffineCore
namespace ODE

/-- Barrier argument: if `r` starts in `[α, β]`, cannot increase just above `β` and cannot decrease
just below `α` (within `ε` of either edge), then `r` stays in `[α, β]` on all of `[a, b]`. -/
theorem trap_Icc {r r' : ℝ → ℝ} {a b α β ε : ℝ} (hε : 0 < ε)
    (hrc : ContinuousOn r (Icc a b)) (hr : ∀ t ∈ Ioo a b, HasDerivAt r (r' t) t)
    (h0 : r a ∈ Icc α β)
    (hhi : ∀ t ∈ Ioo a b, β < r t → r t < β + ε → r' t ≤ 0)
    (hlo : ∀ t ∈ Ioo a b, α - ε < r t → r t < α → 0 ≤ r' t) :
    ∀ t ∈ Icc a b, r t ∈ Icc α β := by
  have hup : ∀ t ∈ Icc a b, r t - β ≤ 0 := by
    refine BoussinesqBlowup.Kit.scalar_comparison_barrier_aux (P := fun t ↦ r t - β)
      (P' := r') hε (hrc.sub continuousOn_const) (by linarith [h0.2]) ?_
    intro t ht h1 h2
    exact ⟨(hr t ht).sub_const β, hhi t ht (by linarith) (by linarith)⟩
  have hdn : ∀ t ∈ Icc a b, α - r t ≤ 0 := by
    refine BoussinesqBlowup.Kit.scalar_comparison_barrier_aux (P := fun t ↦ α - r t)
      (P' := fun t ↦ - r' t) hε (continuousOn_const.sub hrc) (by linarith [h0.1]) ?_
    intro t ht h1 h2
    exact ⟨(hr t ht).const_sub α, by linarith [hlo t ht (by linarith) (by linarith)]⟩
  intro t ht
  exact ⟨by linarith [hdn t ht], by linarith [hup t ht]⟩

/-- Riccati tracking. Let `u' = b - a u²` with `a > 0`, and let `u* > 0` satisfy `a u*² = b` and
`u*' = u* ℓ` with `|ℓ| ≤ μ a u*` for some `μ ∈ (0, 1)`. If `u / u*` starts in `[1 - μ, 1 + μ]`, it
stays there on `[a, b]`. -/
theorem riccati_tracking {u us ac bc ℓ : ℝ → ℝ} {a b μ : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (huc : ContinuousOn u (Icc a b)) (husc : ContinuousOn us (Icc a b))
    (hu : ∀ t ∈ Ioo a b, HasDerivAt u (bc t - ac t * u t ^ 2) t)
    (hus : ∀ t ∈ Ioo a b, HasDerivAt us (us t * ℓ t) t)
    (hpos : ∀ t ∈ Icc a b, 0 < us t) (hac : ∀ t ∈ Ioo a b, 0 < ac t)
    (hrel : ∀ t ∈ Ioo a b, ac t * us t ^ 2 = bc t)
    (hℓ : ∀ t ∈ Ioo a b, |ℓ t| ≤ μ * (ac t * us t))
    (h0 : u a / us a ∈ Icc (1 - μ) (1 + μ)) :
    ∀ t ∈ Icc a b, u t / us t ∈ Icc (1 - μ) (1 + μ) := by
  set r : ℝ → ℝ := fun t ↦ u t / us t with hr
  have hrd : ∀ t ∈ Ioo a b,
      HasDerivAt r (ac t * us t * (1 - r t ^ 2) - r t * ℓ t) t := by
    intro t ht
    have hne : us t ≠ 0 := (hpos t (Ioo_subset_Icc_self ht)).ne'
    have h1 := (hu t ht).div (hus t ht) hne
    have heq : ((bc t - ac t * u t ^ 2) * us t - u t * (us t * ℓ t)) / us t ^ 2 =
        ac t * us t * (1 - r t ^ 2) - r t * ℓ t := by
      simp only [hr]
      rw [← hrel t ht]
      field_simp
    rw [heq] at h1
    exact h1
  have hrc : ContinuousOn r (Icc a b) := huc.div husc (fun t ht ↦ (hpos t ht).ne')
  have htrap := trap_Icc (r := r) (ε := (1 - μ) / 2) (by linarith) hrc hrd h0 ?_ ?_
  · exact htrap
  · intro t ht h1 h2
    have hγ : 0 < ac t * us t := mul_pos (hac t ht) (hpos t (Ioo_subset_Icc_self ht))
    have hℓt := hℓ t ht
    have hrpos : 0 < r t := by linarith
    have hb1 : - (r t * ℓ t) ≤ r t * (μ * (ac t * us t)) := by
      have := abs_le.1 hℓt
      nlinarith [this.1, this.2, hrpos.le]
    have hb2 : 1 < r t * (r t - μ) := by nlinarith
    nlinarith [hb1, hb2, hγ]
  · intro t ht h1 h2
    have hγ : 0 < ac t * us t := mul_pos (hac t ht) (hpos t (Ioo_subset_Icc_self ht))
    have hℓt := hℓ t ht
    have hrpos : 0 < r t := by linarith
    have hb1 : r t * ℓ t ≤ r t * (μ * (ac t * us t)) := by
      have := abs_le.1 hℓt
      nlinarith [this.1, this.2, hrpos.le]
    have hb2 : r t * (r t + μ) < 1 := by nlinarith
    nlinarith [hb1, hb2, hγ]

/-- Quadrant invariance: for `Θ' = a Ω`, `Ω' = b Θ` with `a > 0`, `b ≥ 0` and both amplitudes
negative at the start, `Θ` and `Ω` never rise above their initial values. -/
private theorem quadrant_invariant {Θ Ω ac bc : ℝ → ℝ} {a b : ℝ}
    (hΘc : ContinuousOn Θ (Icc a b)) (hΩc : ContinuousOn Ω (Icc a b))
    (hΘ : ∀ t ∈ Ioo a b, HasDerivAt Θ (ac t * Ω t) t)
    (hΩ : ∀ t ∈ Ioo a b, HasDerivAt Ω (bc t * Θ t) t)
    (hac : ∀ t ∈ Ioo a b, 0 < ac t) (hbc : ∀ t ∈ Ioo a b, 0 ≤ bc t)
    (hΘ0 : Θ a < 0) (hΩ0 : Ω a < 0) :
    ∀ t ∈ Icc a b, Θ t ≤ Θ a ∧ Ω t ≤ Ω a := by
  rcases lt_or_ge b a with hba | hab
  · intro t ht; exact absurd (ht.1.trans ht.2) (not_le.2 hba)
  refine induction_Icc hab (fun t ↦ Θ t ≤ Θ a ∧ Ω t ≤ Ω a) ⟨le_rfl, le_rfl⟩ ?_ ?_
  · intro t ht hprev
    have htb : t ∈ Icc a b := ⟨ht.1.le, ht.2⟩
    have : (𝓝[Ico a t] t).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico ht.1.ne]
      exact ⟨ht.1.le, le_rfl⟩
    have hsub : Ico a t ⊆ Icc a b := Ico_subset_Icc_self.trans (Icc_subset_Icc le_rfl ht.2)
    have h1 : Tendsto Θ (𝓝[Ico a t] t) (𝓝 (Θ t)) := ((hΘc t htb).mono hsub).tendsto
    have h2 : Tendsto Ω (𝓝[Ico a t] t) (𝓝 (Ω t)) := ((hΩc t htb).mono hsub).tendsto
    exact ⟨le_of_tendsto_of_tendsto h1 tendsto_const_nhds
        (eventually_nhdsWithin_of_forall (fun s hs ↦ (hprev s hs).1)),
      le_of_tendsto_of_tendsto h2 tendsto_const_nhds
        (eventually_nhdsWithin_of_forall (fun s hs ↦ (hprev s hs).2))⟩
  · intro t ht hupto
    have htb : t ∈ Icc a b := ⟨ht.1, ht.2.le⟩
    have hevΘ : ∀ᶠ s in 𝓝[Icc a b] t, Θ s < 0 :=
      (hΘc t htb).tendsto (eventually_lt_nhds (by linarith [(hupto t ⟨ht.1, le_rfl⟩).1]))
    have hevΩ : ∀ᶠ s in 𝓝[Icc a b] t, Ω s < 0 :=
      (hΩc t htb).tendsto (eventually_lt_nhds (by linarith [(hupto t ⟨ht.1, le_rfl⟩).2]))
    obtain ⟨ε, hε, hball⟩ : ∃ ε > 0, ∀ s ∈ Icc a b, dist s t < ε → Θ s < 0 ∧ Ω s < 0 := by
      have := hevΘ.and hevΩ
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at this
      obtain ⟨ε, hε, h⟩ := this
      exact ⟨ε, hε, fun s hs hd ↦ h hd hs⟩
    refine ⟨ε / 2, half_pos hε, fun s hs hsb ↦ ?_⟩
    have hneg : ∀ w ∈ Icc a s, Θ w < 0 ∧ Ω w < 0 := by
      intro w hw
      rcases le_or_gt w t with hwt | hwt
      · have := hupto w ⟨hw.1, hwt⟩
        exact ⟨by linarith [this.1], by linarith [this.2]⟩
      · have hd : dist w t < ε := by
          rw [Real.dist_eq, abs_of_pos (sub_pos.2 hwt)]; linarith [hw.2, hs.2]
        exact hball w ⟨hw.1, hw.2.trans hsb⟩ hd
    have hsub : Icc a s ⊆ Icc a b := Icc_subset_Icc le_rfl hsb
    have has : a ≤ s := ht.1.trans hs.1.le
    have hΘanti : AntitoneOn Θ (Icc a s) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc a s) (hΘc.mono hsub)
      · rw [interior_Icc]
        exact fun w hw ↦
            (hΘ w ⟨hw.1, lt_of_lt_of_le hw.2 hsb⟩).differentiableAt.differentiableWithinAt
      · rw [interior_Icc]
        intro w hw
        rw [(hΘ w ⟨hw.1, lt_of_lt_of_le hw.2 hsb⟩).deriv]
        have := (hneg w (Ioo_subset_Icc_self hw)).2
        nlinarith [hac w ⟨hw.1, lt_of_lt_of_le hw.2 hsb⟩]
    have hΩanti : AntitoneOn Ω (Icc a s) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc a s) (hΩc.mono hsub)
      · rw [interior_Icc]
        exact fun w hw ↦
            (hΩ w ⟨hw.1, lt_of_lt_of_le hw.2 hsb⟩).differentiableAt.differentiableWithinAt
      · rw [interior_Icc]
        intro w hw
        rw [(hΩ w ⟨hw.1, lt_of_lt_of_le hw.2 hsb⟩).deriv]
        have := (hneg w (Ioo_subset_Icc_self hw)).1
        nlinarith [hbc w ⟨hw.1, lt_of_lt_of_le hw.2 hsb⟩]
    exact ⟨hΘanti ⟨le_rfl, has⟩ ⟨has, le_rfl⟩ has, hΩanti ⟨le_rfl, has⟩ ⟨has, le_rfl⟩ has⟩

/-- Under the hypotheses of `quadrant_invariant`, `Θ` and `Ω` stay negative on all of `[a, b]`. -/
theorem quadrant_invariant_neg {Θ Ω ac bc : ℝ → ℝ} {a b : ℝ}
    (hΘc : ContinuousOn Θ (Icc a b)) (hΩc : ContinuousOn Ω (Icc a b))
    (hΘ : ∀ t ∈ Ioo a b, HasDerivAt Θ (ac t * Ω t) t)
    (hΩ : ∀ t ∈ Ioo a b, HasDerivAt Ω (bc t * Θ t) t)
    (hac : ∀ t ∈ Ioo a b, 0 < ac t) (hbc : ∀ t ∈ Ioo a b, 0 ≤ bc t)
    (hΘ0 : Θ a < 0) (hΩ0 : Ω a < 0) :
    ∀ t ∈ Icc a b, Θ t < 0 ∧ Ω t < 0 := fun t ht ↦
  let h := quadrant_invariant hΘc hΩc hΘ hΩ hac hbc hΘ0 hΩ0 t ht
  ⟨lt_of_le_of_lt h.1 hΘ0, lt_of_le_of_lt h.2 hΩ0⟩

/-- If `v > 0` initially and `v' ≥ -κ v²` wherever `v > 0`, with `κ ≥ 0`, then `v` stays positive
and `1 / v t ≤ 1 / v a + κ (t - a)`. -/
theorem inv_le_of_deriv_ge_neg_sq {v v' : ℝ → ℝ} {a b κ : ℝ} (hκ : 0 ≤ κ)
    (hvc : ContinuousOn v (Icc a b)) (hv : ∀ t ∈ Ioo a b, HasDerivAt v (v' t) t)
    (hineq : ∀ t ∈ Ioo a b, 0 < v t → -κ * v t ^ 2 ≤ v' t) (h0 : 0 < v a) :
    ∀ t ∈ Icc a b, 0 < v t ∧ (v t)⁻¹ ≤ (v a)⁻¹ + κ * (t - a) := by
  rcases lt_or_ge b a with hba | hab
  · intro t ht; exact absurd (ht.1.trans ht.2) (not_le.2 hba)
  refine induction_Icc hab (fun t ↦ 0 < v t ∧ (v t)⁻¹ ≤ (v a)⁻¹ + κ * (t - a))
    ⟨h0, by simp⟩ ?_ ?_
  · intro t ht hprev
    have htb : t ∈ Icc a b := ⟨ht.1.le, ht.2⟩
    have : (𝓝[Ico a t] t).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico ht.1.ne]
      exact ⟨ht.1.le, le_rfl⟩
    have hsub : Ico a t ⊆ Icc a b := Ico_subset_Icc_self.trans (Icc_subset_Icc le_rfl ht.2)
    have hlim : Tendsto v (𝓝[Ico a t] t) (𝓝 (v t)) := ((hvc t htb).mono hsub).tendsto
    set c : ℝ := ((v a)⁻¹ + κ * (t - a))⁻¹ with hc
    have hden : 0 < (v a)⁻¹ + κ * (t - a) := by
      have : 0 ≤ κ * (t - a) := mul_nonneg hκ (by linarith [ht.1])
      have : 0 < (v a)⁻¹ := inv_pos.2 h0
      linarith
    have hcpos : 0 < c := inv_pos.2 hden
    have hlow : ∀ s ∈ Ico a t, c ≤ v s := by
      intro s hs
      obtain ⟨hvs, hinv⟩ := hprev s hs
      have h1 : (v s)⁻¹ ≤ (v a)⁻¹ + κ * (t - a) := by cas
      have h2 := inv_anti₀ (inv_pos.2 hvs) h1
      rw [inv_inv] at h2
      rw [hc]; exact h2
    have hvt : c ≤ v t :=
      le_of_tendsto_of_tendsto tendsto_const_nhds hlim (eventually_nhdsWithin_of_forall hlow)
    have hvtpos : 0 < v t := lt_of_lt_of_le hcpos hvt
    refine ⟨hvtpos, ?_⟩
    have hlim2 : Tendsto (fun s ↦ (v s)⁻¹ - κ * (s - a)) (𝓝[Ico a t] t)
        (𝓝 ((v t)⁻¹ - κ * (t - a))) := by
      refine (hlim.inv₀ hvtpos.ne').sub ?_
      exact ((continuous_const.mul (continuous_id.sub continuous_const)).tendsto t).mono_left
        nhdsWithin_le_nhds
    have key := le_of_tendsto_of_tendsto hlim2 (tendsto_const_nhds (x := (v a)⁻¹))
      (eventually_nhdsWithin_of_forall (fun s hs ↦ by grind))
    linarith
  · intro t ht hupto
    have htb : t ∈ Icc a b := ⟨ht.1, ht.2.le⟩
    have hvt : 0 < v t := (hupto t ⟨ht.1, le_rfl⟩).1
    have hev : ∀ᶠ s in 𝓝[Icc a b] t, 0 < v s := (hvc t htb).tendsto (eventually_gt_nhds hvt)
    obtain ⟨ε, hε, hball⟩ : ∃ ε > 0, ∀ s ∈ Icc a b, dist s t < ε → 0 < v s := by
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
      obtain ⟨ε, hε, h⟩ := hev
      exact ⟨ε, hε, fun s hs hd ↦ h hd hs⟩
    refine ⟨ε / 2, half_pos hε, fun s hs hsb ↦ ?_⟩
    have hsub : Icc a s ⊆ Icc a b := Icc_subset_Icc le_rfl hsb
    have hposall : ∀ w ∈ Icc a s, 0 < v w := by
      intro w hw
      rcases le_or_gt w t with hwt | hwt
      · exact (hupto w ⟨hw.1, hwt⟩).1
      · have hd : dist w t < ε := by
          rw [Real.dist_eq, abs_of_pos (sub_pos.2 hwt)]; linarith [hw.2, hs.2]
        exact hball w ⟨hw.1, hw.2.trans hsb⟩ hd
    have has : a ≤ s := ht.1.trans hs.1.le
    refine ⟨hposall s ⟨has, le_rfl⟩, ?_⟩
    set w : ℝ → ℝ := fun r ↦ (v r)⁻¹ with hw
    have hwc : ContinuousOn w (Icc a s) := (hvc.mono hsub).inv₀ (fun r hr ↦ (hposall r hr).ne')
    have hwd : ∀ r ∈ Ioo a s, HasDerivAt w (-(v' r) / v r ^ 2) r := by
      intro r hr
      exact (hv r ⟨hr.1, lt_of_lt_of_le hr.2 hsb⟩).inv (hposall r (Ioo_subset_Icc_self hr)).ne'
    have hmvt := (convex_Icc a s).image_sub_le_mul_sub_of_deriv_le (C := κ) hwc ?_ ?_ a
        ⟨le_rfl, has⟩ s
      ⟨has, le_rfl⟩ has
    · simp only [hw] at hmvt
      linarith
    · rw [interior_Icc]
      exact fun r hr ↦ (hwd r hr).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro r hr
      rw [(hwd r hr).deriv]
      have hvr := hposall r (Ioo_subset_Icc_self hr)
      have hin := hineq r ⟨hr.1, lt_of_lt_of_le hr.2 hsb⟩ hvr
      rw [div_le_iff₀ (by positivity)]
      nlinarith

end ODE
end AffineCore
