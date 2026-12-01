/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import Mathlib.MeasureTheory.Group.LIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# A product rule from two-time increments

## Motivation

Let `u` and `v` be two weak solutions of an evolution equation, and `p(t) = ⟨u(t), v(t)⟩`. Each
solution is only weakly differentiable in time, with a derivative in a dual space, so the
classical product rule makes no sense. What one has is a formula for increments,

`p(t') - p(t) = ∫_t^{t'} A(s, t') ds + ∫_t^{t'} B(s, t) ds`,

where `A(s, τ) = ⟨u'(s), v(τ)⟩` and `B(s, τ) = ⟨v'(s), u(τ)⟩` pair the derivative of one
solution at time `s` with the other solution at a different time `τ`. When is
`p' = A(s, s) + B(s, s)`? This is the step of the uniqueness theorem of Prodi and Serrin (the
condition (1.3) of Hou, Wang and Yang, arXiv:2509.25116v3) where one solution is tested with
the other.

## The idea

Take `t' = t + h`, integrate in `t` over `[c, d]` and divide by `h`. The left side is a
difference of two averages of `p` over `[d, d + h]` and `[c, c + h]`, which tend to
`p(d) - p(c)` at Lebesgue points. On the right side replace the second time by `s`. The error
is an average over `σ ∈ (0, h]` of the integrals `∫ |A(s, s + (h - σ)) - A(s, s)| ds` and
`∫ |B(s, s - σ) - B(s, s)| ds` (Tonelli), and these are small when the kernels are continuous
in mean across the diagonal. What remains is the same difference of averages for the primitive
of `A(s, s) + B(s, s)`, which is continuous.

## Main results

* `exists_forall_sub_eq_intervalIntegral_diagonal` (**all** locally integrable `p`, all jointly
  measurable kernels that are continuous in mean across the diagonal, all intervals): there is
  a set `L` of full measure in `(a, b)` such that
  `p(d) - p(c) = ∫_c^d (A(s, s) + B(s, s)) ds` for all `c ≤ d` in `L`.

## Relations

Uses Mathlib's `LocallyIntegrable.ae_hasDerivAt_integral` (Lebesgue differentiation),
`lintegral_lintegral_swap` (Tonelli) and `lintegral_add_right_eq_self`. PDEAtlas's
`HasGelfandWeakTimeDerivativeOn.cross_energy_identity` is the product rule for two trajectories
in `L²(V)` with derivatives in `L²(V*)`; there both kernels are bounded by a product of two
`L²` functions, which is one way to be continuous in mean. The lemma here does not need a
Gelfand triple, and covers a derivative that is only in `L¹(V*)` when the other solution makes
up for it. Used by `PDE.Analysis.Evolution.WeakStrong.IsWeakSolution.exists_cross_identity`.

## What stays open

The identity is proved between points of a set of full measure. It extends to all points when
`p` is continuous, which is not assumed. PDEAtlas's cross energy identity is not derived from
this lemma in Lean; the remark above about it is a remark.
-/

@[expose] public section

open MeasureTheory Set Filter Function
open scoped ENNReal Topology

namespace PDE.Analysis.Evolution

set_option linter.missingDocs true

/-- A set integral over `(c, d]` of a translate is the integral over the translated
interval. This is the invariance of Lebesgue measure under translation
(`lintegral_add_right_eq_self`) for the indicator of an interval. -/
theorem setLIntegral_Ioc_comp_add_right (f : ℝ → ℝ≥0∞) (c d σ : ℝ) :
    ∫⁻ t in Ioc c d, f (t + σ) = ∫⁻ s in Ioc (c + σ) (d + σ), f s := by
  rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioc,
    ← lintegral_add_right_eq_self ((Ioc (c + σ) (d + σ)).indicator f) σ]
  refine lintegral_congr fun t ↦ ?_
  by_cases ht : t ∈ Ioc c d
  · have ht' : t + σ ∈ Ioc (c + σ) (d + σ) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [indicator_of_mem ht, indicator_of_mem ht']
  · have ht' : t + σ ∉ Ioc (c + σ) (d + σ) := fun h' ↦
      ht ⟨by linarith [h'.1], by linarith [h'.2]⟩
    rw [indicator_of_notMem ht, indicator_of_notMem ht']

/-- For a locally integrable `f`, the integral over `[c, d]` of the increments
`f(t + h) - f(t)` is the difference of the integrals of `f` over `[d, d + h]` and
`[c, c + h]`. -/
theorem intervalIntegral_comp_add_sub {f : ℝ → ℝ} (hf : LocallyIntegrable f volume)
    (c d h : ℝ) :
    ∫ t in c..d, (f (t + h) - f t) = (∫ t in d..(d + h), f t) - ∫ t in c..(c + h), f t := by
  have hi : ∀ x y : ℝ, IntervalIntegrable f volume x y := fun x y ↦
    (hf.integrableOn_isCompact isCompact_uIcc).intervalIntegrable
  have i₁ : IntervalIntegrable (fun t ↦ f (t + h)) volume c d := by
    simpa using (hi (c + h) (d + h)).comp_add_right h
  rw [intervalIntegral.integral_sub i₁ (hi c d), intervalIntegral.integral_comp_add_right,
    intervalIntegral.integral_interval_sub_interval_comm (hi _ _) (hi _ _) (hi _ _),
    intervalIntegral.integral_symm c (c + h), intervalIntegral.integral_symm d (d + h)]
  ring

/-- Where the primitive of `f` from `x` has the derivative `f x`, the averages of `f` over
`[x, x + h]` tend to `f x` as `h → 0⁺`. This is Mathlib's `HasDerivAt.tendsto_slope_zero_right`
for the primitive. -/
theorem tendsto_inv_mul_intervalIntegral_add {f : ℝ → ℝ} {x : ℝ}
    (hx : HasDerivAt (fun u ↦ ∫ t in x..u, f t) (f x) x) :
    Tendsto (fun h : ℝ ↦ h⁻¹ * ∫ t in x..(x + h), f t) (𝓝[>] 0) (𝓝 (f x)) := by
  have h := hx.tendsto_slope_zero_right
  simpa only [intervalIntegral.integral_same, sub_zero, smul_eq_mul] using h

/-- **The error of the two-time kernels.** Let `A` and `B` be jointly measurable, and suppose
that for every `ρ ∈ [0, h]` the integrals over `(a, b)` of `|A(s, s + ρ) - A(s, s)|` and of
`|B(s, s - ρ) - B(s, s)|` are at most `ε`. Then, for `a ≤ c` and `d + h < b`,

`∫_c^d ∫_t^{t+h} (|A(s, t + h) - A(s, s)| + |B(s, t) - B(s, s)|) ds dt ≤ 2 ε h`.

Proof: substitute `s = t + σ`, exchange the integrals, and translate in `t`. -/
theorem lintegral_lintegral_two_time_le {A B : ℝ → ℝ → ℝ} (hA : Measurable (uncurry A))
    (hB : Measurable (uncurry B)) {a b c d h : ℝ} {ε : ℝ≥0∞} (hac : a ≤ c) (hdb : d + h < b)
    (hAε : ∀ ρ ∈ Icc (0 : ℝ) h, ∫⁻ s in Ioo a b, ‖A s (s + ρ) - A s s‖ₑ ≤ ε)
    (hBε : ∀ ρ ∈ Icc (0 : ℝ) h, ∫⁻ s in Ioo a b, ‖B s (s - ρ) - B s s‖ₑ ≤ ε) :
    ∫⁻ t in Ioc c d, ∫⁻ s in Ioc t (t + h), (‖A s (t + h) - A s s‖ₑ + ‖B s t - B s s‖ₑ) ≤
      2 * ε * ENNReal.ofReal h := by
  -- substitute `s = σ + t`
  have hsub : ∀ t : ℝ,
      ∫⁻ s in Ioc t (t + h), (‖A s (t + h) - A s s‖ₑ + ‖B s t - B s s‖ₑ) =
        ∫⁻ σ in Ioc 0 h, (‖A (σ + t) (t + h) - A (σ + t) (σ + t)‖ₑ +
          ‖B (σ + t) t - B (σ + t) (σ + t)‖ₑ) := fun t ↦ by
    have h' := setLIntegral_Ioc_comp_add_right
      (fun s ↦ ‖A s (t + h) - A s s‖ₑ + ‖B s t - B s s‖ₑ) 0 h t
    rw [zero_add, add_comm h t] at h'
    exact h'.symm
  simp only [hsub]
  -- exchange the integrals
  have hm₁ : Measurable fun z : ℝ × ℝ ↦
      ‖A (z.2 + z.1) (z.1 + h) - A (z.2 + z.1) (z.2 + z.1)‖ₑ :=
    ((hA.comp ((measurable_snd.add measurable_fst).prodMk (measurable_fst.add_const h))).sub
      (hA.comp ((measurable_snd.add measurable_fst).prodMk
        (measurable_snd.add measurable_fst)))).eNorm
  have hm₂ : Measurable fun z : ℝ × ℝ ↦ ‖B (z.2 + z.1) z.1 - B (z.2 + z.1) (z.2 + z.1)‖ₑ :=
    ((hB.comp ((measurable_snd.add measurable_fst).prodMk measurable_fst)).sub
      (hB.comp ((measurable_snd.add measurable_fst).prodMk
        (measurable_snd.add measurable_fst)))).eNorm
  have hswap := lintegral_lintegral_swap (μ := volume.restrict (Ioc c d))
    (ν := volume.restrict (Ioc (0 : ℝ) h))
    (f := fun t σ ↦ ‖A (σ + t) (t + h) - A (σ + t) (σ + t)‖ₑ +
      ‖B (σ + t) t - B (σ + t) (σ + t)‖ₑ) (hm₁.add hm₂).aemeasurable
  rw [hswap]
  -- each `σ`
  have hσ : ∀ σ ∈ Ioc (0 : ℝ) h, ∫⁻ t in Ioc c d, (‖A (σ + t) (t + h) - A (σ + t) (σ + t)‖ₑ +
      ‖B (σ + t) t - B (σ + t) (σ + t)‖ₑ) ≤ 2 * ε := fun σ hσ ↦ by
    have hmA : Measurable fun t : ℝ ↦ ‖A (σ + t) (t + h) - A (σ + t) (σ + t)‖ₑ :=
      hm₁.comp (measurable_id.prodMk measurable_const)
    rw [lintegral_add_left hmA, two_mul]
    refine add_le_add ?_ ?_
    · calc ∫⁻ t in Ioc c d, ‖A (σ + t) (t + h) - A (σ + t) (σ + t)‖ₑ
          = ∫⁻ t in Ioc c d, (fun s ↦ ‖A s (s + (h - σ)) - A s s‖ₑ) (t + σ) := by
            refine lintegral_congr fun t ↦ ?_
            simp only [add_comm σ t, add_add_sub_cancel]
        _ = ∫⁻ s in Ioc (c + σ) (d + σ), ‖A s (s + (h - σ)) - A s s‖ₑ :=
            setLIntegral_Ioc_comp_add_right (fun s ↦ ‖A s (s + (h - σ)) - A s s‖ₑ) c d σ
        _ ≤ ∫⁻ s in Ioo a b, ‖A s (s + (h - σ)) - A s s‖ₑ :=
            lintegral_mono_set fun s hs ↦
              ⟨by linarith [hs.1, hσ.1], by linarith [hs.2, hσ.2]⟩
        _ ≤ ε := hAε (h - σ) ⟨by linarith [hσ.2], by linarith [hσ.1]⟩
    · calc ∫⁻ t in Ioc c d, ‖B (σ + t) t - B (σ + t) (σ + t)‖ₑ
          = ∫⁻ t in Ioc c d, (fun s ↦ ‖B s (s - σ) - B s s‖ₑ) (t + σ) := by
            refine lintegral_congr fun t ↦ ?_
            simp only [add_comm σ t, add_sub_cancel_right]
        _ = ∫⁻ s in Ioc (c + σ) (d + σ), ‖B s (s - σ) - B s s‖ₑ :=
            setLIntegral_Ioc_comp_add_right (fun s ↦ ‖B s (s - σ) - B s s‖ₑ) c d σ
        _ ≤ ∫⁻ s in Ioo a b, ‖B s (s - σ) - B s s‖ₑ :=
            lintegral_mono_set fun s hs ↦
              ⟨by linarith [hs.1, hσ.1], by linarith [hs.2, hσ.2]⟩
        _ ≤ ε := hBε σ ⟨hσ.1.le, hσ.2⟩
  calc ∫⁻ σ in Ioc (0 : ℝ) h, ∫⁻ t in Ioc c d, (‖A (σ + t) (t + h) - A (σ + t) (σ + t)‖ₑ +
        ‖B (σ + t) t - B (σ + t) (σ + t)‖ₑ)
      ≤ ∫⁻ _ in Ioc (0 : ℝ) h, 2 * ε := setLIntegral_mono' measurableSet_Ioc hσ
    _ = 2 * ε * ENNReal.ofReal h := by
      rw [setLIntegral_const, Real.volume_Ioc, sub_zero]

/-- **The product rule between two good points.** The hypotheses are those of
`exists_forall_sub_eq_intervalIntegral_diagonal`, with `D` an integrable function on the line
that equals the diagonal `A(s, s) + B(s, s)` on `(a, b)`, and `c ≤ d` two points of `(a, b)`
where the primitive of `p` is differentiable with derivative `p`. Then
`p(d) - p(c) = ∫_c^d D`. -/
theorem sub_eq_intervalIntegral_of_two_time {p D : ℝ → ℝ} {A B : ℝ → ℝ → ℝ} {a b c d : ℝ}
    {S : Set ℝ} (hp : LocallyIntegrable p volume) (hD : Integrable D volume)
    (hA : Measurable (uncurry A)) (hB : Measurable (uncurry B))
    (hS : ∀ᵐ t ∂volume.restrict (Ioo a b), t ∈ S)
    (hinc : ∀ t ∈ S, ∀ t' ∈ S, t ≤ t' → IntervalIntegrable (fun s ↦ A s t') volume t t' ∧
      IntervalIntegrable (fun s ↦ B s t) volume t t' ∧
      p t' - p t = (∫ s in t..t', A s t') + ∫ s in t..t', B s t)
    (hDeq : ∀ s ∈ Ioo a b, D s = A s s + B s s)
    (hA1 : ∀ ε : ℝ≥0∞, 0 < ε → ∃ δ > (0 : ℝ), ∀ ρ ∈ Icc (0 : ℝ) δ,
      ∫⁻ s in Ioo a b, ‖A s (s + ρ) - A s s‖ₑ ≤ ε)
    (hB1 : ∀ ε : ℝ≥0∞, 0 < ε → ∃ δ > (0 : ℝ), ∀ ρ ∈ Icc (0 : ℝ) δ,
      ∫⁻ s in Ioo a b, ‖B s (s - ρ) - B s s‖ₑ ≤ ε)
    (hac : a < c) (hcd : c ≤ d) (hdb : d < b)
    (hpc : HasDerivAt (fun u ↦ ∫ s in c..u, p s) (p c) c)
    (hpd : HasDerivAt (fun u ↦ ∫ s in d..u, p s) (p d) d) :
    p d - p c = ∫ s in c..d, D s := by
  set Γ : ℝ → ℝ := fun u ↦ ∫ s in c..u, D s with hΓ
  have hΓc : Continuous Γ := hD.continuous_primitive c
  have hΓloc : LocallyIntegrable Γ volume := hΓc.locallyIntegrable
  have hΓ0 : Γ c = 0 := intervalIntegral.integral_same
  have hpi : ∀ x y : ℝ, IntervalIntegrable p volume x y := fun x y ↦
    (hp.integrableOn_isCompact isCompact_uIcc).intervalIntegrable
  have hder : ∀ x, HasDerivAt (fun u ↦ ∫ t in x..u, Γ t) (Γ x) x := fun x ↦
    intervalIntegral.integral_hasDerivAt_right (hΓc.intervalIntegrable _ _)
      hΓc.aestronglyMeasurable.stronglyMeasurableAtFilter hΓc.continuousAt
  -- the two limits of averages
  have hlim : Tendsto (fun h : ℝ ↦
      h⁻¹ * ((∫ t in d..(d + h), p t) - ∫ t in c..(c + h), p t) -
        h⁻¹ * ((∫ t in d..(d + h), Γ t) - ∫ t in c..(c + h), Γ t))
      (𝓝[>] 0) (𝓝 (p d - p c - (Γ d - Γ c))) := by
    have h1 := (tendsto_inv_mul_intervalIntegral_add hpd).sub
      (tendsto_inv_mul_intervalIntegral_add hpc)
    have h2 := (tendsto_inv_mul_intervalIntegral_add (hder d)).sub
      (tendsto_inv_mul_intervalIntegral_add (hder c))
    simpa only [mul_sub] using h1.sub h2
  -- the difference of the averages is small
  have hS' : ∀ᵐ s ∂volume, s ∈ Ioo a b → s ∈ S := (ae_restrict_iff' measurableSet_Ioo).mp hS
  have hsmall : ∀ ε : ℝ, 0 < ε → ∀ᶠ h in 𝓝[>] (0 : ℝ),
      |h⁻¹ * ((∫ t in d..(d + h), p t) - ∫ t in c..(c + h), p t) -
        h⁻¹ * ((∫ t in d..(d + h), Γ t) - ∫ t in c..(c + h), Γ t)| ≤ 2 * ε := fun ε hε ↦ by
    obtain ⟨δA, hδA, hAδ⟩ := hA1 (ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε)
    obtain ⟨δB, hδB, hBδ⟩ := hB1 (ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε)
    have hm : 0 < min δA (min δB (b - d)) := lt_min hδA (lt_min hδB (sub_pos.mpr hdb))
    filter_upwards [Ioo_mem_nhdsGT hm] with h hh
    have hhA : h ≤ δA := hh.2.le.trans (min_le_left _ _)
    have hhB : h ≤ δB := hh.2.le.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hhb : d + h < b := by
      have := hh.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      linarith
    -- the integrand of the difference
    have i₁ : IntervalIntegrable (fun t ↦ p (t + h) - p t) volume c d :=
      (by simpa using (hpi (c + h) (d + h)).comp_add_right h :
        IntervalIntegrable (fun t ↦ p (t + h)) volume c d).sub (hpi c d)
    have i₂ : IntervalIntegrable (fun t ↦ Γ (t + h) - Γ t) volume c d :=
      (by simpa using (hΓc.intervalIntegrable (c + h) (d + h)).comp_add_right h :
        IntervalIntegrable (fun t ↦ Γ (t + h)) volume c d).sub (hΓc.intervalIntegrable c d)
    have hE : h⁻¹ * ((∫ t in d..(d + h), p t) - ∫ t in c..(c + h), p t) -
        h⁻¹ * ((∫ t in d..(d + h), Γ t) - ∫ t in c..(c + h), Γ t) =
        h⁻¹ * ∫ t in c..d, (p (t + h) - p t - (Γ (t + h) - Γ t)) := by
      rw [intervalIntegral.integral_sub i₁ i₂, intervalIntegral_comp_add_sub hp,
        intervalIntegral_comp_add_sub hΓloc]
      ring
    -- the bound of the integrand at almost every `t`
    have hSh : ∀ᵐ t ∂volume, t + h ∈ Ioo a b → t + h ∈ S :=
      (measurePreserving_add_right volume h).quasiMeasurePreserving.tendsto_ae.eventually hS'
    have hpt : ∀ᵐ t ∂volume.restrict (Ioc c d), ‖p (t + h) - p t - (Γ (t + h) - Γ t)‖ₑ ≤
        ∫⁻ s in Ioc t (t + h), (‖A s (t + h) - A s s‖ₑ + ‖B s t - B s s‖ₑ) := by
      filter_upwards [ae_restrict_of_ae hS', ae_restrict_of_ae hSh,
        ae_restrict_mem measurableSet_Ioc] with t h1 h2 htm
      have htS : t ∈ S := h1 ⟨hac.trans htm.1, htm.2.trans_lt hdb⟩
      have hthS : t + h ∈ S := h2 ⟨by linarith [htm.1, hh.1], by linarith [htm.2]⟩
      obtain ⟨iA, iB, hincr⟩ := hinc t htS (t + h) hthS (by linarith [hh.1])
      have iD : IntervalIntegrable D volume t (t + h) := hD.intervalIntegrable
      have hΓd : Γ (t + h) - Γ t = ∫ s in t..(t + h), D s :=
        intervalIntegral.integral_interval_sub_left hD.intervalIntegrable hD.intervalIntegrable
      have iAB : IntervalIntegrable (fun s ↦ A s (t + h) + B s t) volume t (t + h) := iA.add iB
      have hint : p (t + h) - p t - (Γ (t + h) - Γ t) =
          ∫ s in t..(t + h), (A s (t + h) + B s t - D s) := by
        rw [intervalIntegral.integral_sub iAB iD, intervalIntegral.integral_add iA iB, hincr, hΓd]
      rw [hint, intervalIntegral.integral_of_le (by linarith [hh.1])]
      refine (eNorm_integral_le_lintegral_eNorm _).trans
        (setLIntegral_mono' measurableSet_Ioc fun s hs ↦ ?_)
      have hsab : s ∈ Ioo a b := ⟨by linarith [htm.1, hs.1], by linarith [htm.2, hs.2]⟩
      rw [hDeq s hsab, show A s (t + h) + B s t - (A s s + B s s) =
        (A s (t + h) - A s s) + (B s t - B s s) by ring]
      exact eNorm_add_le _ _
    -- the integral of the difference
    have hI : ‖∫ t in c..d, (p (t + h) - p t - (Γ (t + h) - Γ t))‖ₑ ≤
        2 * ENNReal.ofReal ε * ENNReal.ofReal h := by
      rw [intervalIntegral.integral_of_le hcd]
      exact (eNorm_integral_le_lintegral_eNorm _).trans ((lintegral_mono_ae hpt).trans
        (lintegral_lintegral_two_time_le hA hB hac.le hhb
          (fun ρ hρ ↦ hAδ ρ ⟨hρ.1, hρ.2.trans hhA⟩) (fun ρ hρ ↦ hBδ ρ ⟨hρ.1, hρ.2.trans hhB⟩)))
    have hh0 : 0 < h := hh.1
    have hI' : |∫ t in c..d, (p (t + h) - p t - (Γ (t + h) - Γ t))| ≤ 2 * ε * h := by
      have h2 : (2 : ℝ≥0∞) * ENNReal.ofReal ε * ENNReal.ofReal h = ENNReal.ofReal (2 * ε * h) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num),
          ENNReal.ofReal_ofNat]
      rw [h2, ← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (by positivity),
        Real.norm_eq_abs] at hI
      exact hI
    rw [hE, abs_mul, abs_of_pos (inv_pos.mpr hh0)]
    calc h⁻¹ * |∫ t in c..d, (p (t + h) - p t - (Γ (t + h) - Γ t))|
        ≤ h⁻¹ * (2 * ε * h) := mul_le_mul_of_nonneg_left hI' (inv_pos.mpr hh0).le
      _ = 2 * ε := by field_simp
  -- so the limit is zero
  have hzero : p d - p c - (Γ d - Γ c) = 0 := by
    by_contra hne
    have hpos : 0 < |p d - p c - (Γ d - Γ c)| / 4 := by positivity
    have hle := le_of_tendsto hlim.abs (hsmall _ hpos)
    linarith [abs_pos.mpr hne]
  rw [hΓ0, sub_zero] at hzero
  linarith

/-- **A product rule from two-time increments.** Let `p` be locally integrable on the line and
let `A`, `B` be jointly measurable kernels. Suppose that on a set `S` of full measure in
`(a, b)`, for `t ≤ t'` in `S`, the slices `s ↦ A(s, t')` and `s ↦ B(s, t)` are integrable on
`[t, t']` and

`p(t') - p(t) = ∫_t^{t'} A(s, t') ds + ∫_t^{t'} B(s, t) ds`.

Suppose that the diagonals `s ↦ A(s, s)` and `s ↦ B(s, s)` are integrable on `(a, b)`. Suppose
that the kernels are continuous in mean across the diagonal: for every `ε > 0` there is
`δ > 0` such that the integrals over `(a, b)` of `|A(s, s + ρ) - A(s, s)|` and of
`|B(s, s - ρ) - B(s, s)|` are at most `ε` for every `ρ ∈ [0, δ]`. Then there is a set `L` of
full measure in `(a, b)` with

`p(d) - p(c) = ∫_c^d (A(s, s) + B(s, s)) ds` for all `c ≤ d` in `L`.

Why it matters: it is the product rule for `p = ⟨u, v⟩` when `u` and `v` are only weakly
differentiable in time, with derivatives in a dual space; the kernels pair the derivative of
one at time `s` with the other at a second time. Proof: average the increments over
`t' = t + h` and let `h → 0⁺`. The left side converges at Lebesgue points of `p`, and the
error on the right is controlled by the continuity in mean
(`lintegral_lintegral_two_time_le`). The set `L` is the set of points of `(a, b)` where the
primitive of `p` has the derivative `p`. -/
theorem exists_forall_sub_eq_intervalIntegral_diagonal {p : ℝ → ℝ} {A B : ℝ → ℝ → ℝ}
    {a b : ℝ} {S : Set ℝ} (hp : LocallyIntegrable p volume) (hA : Measurable (uncurry A))
    (hB : Measurable (uncurry B)) (hS : ∀ᵐ t ∂volume.restrict (Ioo a b), t ∈ S)
    (hinc : ∀ t ∈ S, ∀ t' ∈ S, t ≤ t' → IntervalIntegrable (fun s ↦ A s t') volume t t' ∧
      IntervalIntegrable (fun s ↦ B s t) volume t t' ∧
      p t' - p t = (∫ s in t..t', A s t') + ∫ s in t..t', B s t)
    (hAd : IntegrableOn (fun s ↦ A s s) (Ioo a b)) (hBd : IntegrableOn (fun s ↦ B s s) (Ioo a b))
    (hA1 : ∀ ε : ℝ≥0∞, 0 < ε → ∃ δ > (0 : ℝ), ∀ ρ ∈ Icc (0 : ℝ) δ,
      ∫⁻ s in Ioo a b, ‖A s (s + ρ) - A s s‖ₑ ≤ ε)
    (hB1 : ∀ ε : ℝ≥0∞, 0 < ε → ∃ δ > (0 : ℝ), ∀ ρ ∈ Icc (0 : ℝ) δ,
      ∫⁻ s in Ioo a b, ‖B s (s - ρ) - B s s‖ₑ ≤ ε) :
    ∃ L : Set ℝ, (∀ᵐ t ∂volume.restrict (Ioo a b), t ∈ L) ∧ ∀ c ∈ L, ∀ d ∈ L, c ≤ d →
      p d - p c = ∫ s in c..d, (A s s + B s s) := by
  refine ⟨{t | t ∈ Ioo a b ∧ ∀ c, HasDerivAt (fun u ↦ ∫ s in c..u, p s) (p t) t}, ?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_restrict_of_ae (LocallyIntegrable.ae_hasDerivAt_integral hp)] with t ht ht'
    exact ⟨ht, ht'⟩
  intro c hc d hd hcd
  have hDint : Integrable ((Ioo a b).indicator fun s ↦ A s s + B s s) volume :=
    (hAd.add hBd).integrable_indicator measurableSet_Ioo
  have hdiag : ∫ s in c..d, (A s s + B s s) =
      ∫ s in c..d, (Ioo a b).indicator (fun s ↦ A s s + B s s) s := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hcd] at hs
    have hsm : s ∈ Ioo a b := ⟨hc.1.1.trans_le hs.1, hs.2.trans_lt hd.1.2⟩
    exact (indicator_of_mem hsm fun s ↦ A s s + B s s).symm
  rw [hdiag]
  exact sub_eq_intervalIntegral_of_two_time hp hDint hA hB hS hinc
    (fun s hs ↦ indicator_of_mem hs _) hA1 hB1 hc.1.1 hcd hd.1.2 (hc.2 c) (hd.2 d)

end PDE.Analysis.Evolution
