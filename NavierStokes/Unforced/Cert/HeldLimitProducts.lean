/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.Cert.Statement
public import PDE.Analysis.ENNReal.Basic
public import PDE.Analysis.Lp.Functions
public import PDE.Analysis.MeasureTheory.Integrability
public import PDE.Analysis.MeasureTheory.Lintegral

/-!
# The limit of a product of two locally convergent periodic sequences against a test field

A product of two sequences that converge only in `L²` of a period times every ball still passes to
the limit when integrated against a test field. The main result is
`Breakdown.Cert.Internal.HeldLimit.scalar_product_integral_tendsto`: for such scalars `sₙ → s₀` and
fields `cₙ → c₀` of period one in time, `∫ sₙ ⟨cₙ, φ⟩ → ∫ s₀ ⟨c₀, φ⟩` for every test field `φ`. The
reason is that `φ` vanishes outside a box `[-N, N] × B_R`. `NavierStokes.Unforced.Cert.HeldLimit`
applies it with `sₙ` a velocity component and `cₙ` a gradient column.

## Motivation

In the limit of held solutions the nonlinear term `(u·∇)u` is a sum of products of a component
of the velocity and a column of the gradient. Each factor converges only locally, in `L²` of a
period times a ball. Is that enough to pass to the limit in the integral against a test field?
This module proves that it is. It serves the continuity of the multiplier in the fixed point
argument that leads from a certificate to a weak profile (question `unforced`); the chains
certificate and cell reach it.

## The idea

A test field `φ` is bounded and vanishes outside a box `[-N, N] × B_R`. For a function of
period one in time, the integral over this box is at most `2N` times the integral over one
period times the ball. So the scalars `sₙ` converge to `s₀` in `L²` of the box, and so do the
functions `⟨cₙ, φ⟩`, because `|⟨c, φ⟩| ≤ M |c|`. The integral of a product of two functions is
their inner product in `L²`, which is continuous. Hence `∫ sₙ ⟨cₙ, φ⟩ → ∫ s₀ ⟨c₀, φ⟩`.

## Main results

* **general lemma** `Breakdown.Cert.Internal.HeldLimit.scalar_product_integral_tendsto`: let `sₙ`,
  `s₀` be real functions and `cₙ`, `c₀` fields on `ℝ × ℝ³`, measurable and of period one in time,
  with `s₀`, `c₀` square integrable over a period times every ball, and with `sₙ → s₀`, `cₙ → c₀` in
  `L²` of a period times every ball. Then for every divergence-free space-time test field `φ` the
  functions `sₙ ⟨cₙ, φ⟩` are integrable for large `n`, `s₀ ⟨c₀, φ⟩` is integrable, and
  `∫ sₙ ⟨cₙ, φ⟩ → ∫ s₀ ⟨c₀, φ⟩`.
* **general lemma** `Breakdown.Cert.Internal.HeldLimitProducts.tendsto_integral_mul_of_eLpNorm`: on
  any measure space, if `fₙ → f₀` and `gₙ → g₀` in `L²` with `f₀`, `g₀` in `L²`, then
  `∫ fₙ gₙ → ∫ f₀ g₀`.
* **general lemma** `Breakdown.Cert.Internal.HeldLimitProducts.lintegral_box_le`: for a function `h`
  of period one in time, the integral of `h` over `[-N, N] × B_R` is at most `2N` times its integral
  over one period times `B_R`.
* **general lemma** `Breakdown.Cert.Internal.HeldLimitProducts.lintegral_inner_sub_le`: if
  `|w| ≤ M`, then `∫ |⟨u, w⟩ - ⟨v, w⟩|² ≤ M² ∫ |u - v|²`.
* **general lemma** `Breakdown.Cert.Internal.HeldLimitProducts.integral_mul_eq_inner`: for real `u`,
  `v` in `L²`, `∫ u v` is the inner product of their classes.

The other 11 public declarations are elementary facts on `L²` seminorms and on integrals of
periodic functions over intervals of integer length.

## Relations

The module imports only `NavierStokes.Unforced.Cert.Statement`, for the integrals over a
period. `NavierStokes.Unforced.Cert.HeldLimit` uses the main lemma in
`Breakdown.Cert.Internal.HeldLimit.column_integral_tendsto`, with `sₙ` a component of the
velocity and `cₙ` a column of the gradient.

The module uses the shared lemmas `PDE.Analysis.tendsto_eLpNorm_sub_of_lintegral` of
`PDE.Analysis.Lp.Functions`.

## What stays open

Nothing: the lemmas are proved as stated. The local convergence is a hypothesis here; for
readings of solutions of the free problem it is proved in
`NavierStokes.Unforced.Cert.HeldLimitReadings`.
-/

open PDE.Analysis

@[expose] public section

open scoped ENNReal Topology
open MeasureTheory Filter Set

noncomputable section

namespace Breakdown.Cert

namespace Internal.HeldLimitProducts

/-- For real `u`, `v` in `L²`, `∫ u v` is the inner product of their classes. -/
theorem integral_mul_eq_inner {α : Type*} [MeasurableSpace α] {μ : Measure α} {u v : α → ℝ}
    (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    ∫ a, u a * v a ∂μ = inner ℝ (hu.toLp u) (hv.toLp v) := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hu.coeFn_toLp, hv.coeFn_toLp] with a h1 h2
  rw [h1, h2, Real.inner_apply]

/-- On any measure space, if `fₙ → f₀` and `gₙ → g₀` in `L²` with `f₀`, `g₀` in `L²`, then
`∫ fₙ gₙ → ∫ f₀ g₀`. -/
theorem tendsto_integral_mul_of_eLpNorm {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f g : ℕ → α → ℝ) (f₀ g₀ : α → ℝ)
    (_hf : ∀ n, AEStronglyMeasurable (f n) μ) (_hg : ∀ n, AEStronglyMeasurable (g n) μ)
    (hf₀ : MemLp f₀ 2 μ) (hg₀ : MemLp g₀ 2 μ)
    (hfc : Tendsto (fun n => eLpNorm (f n - f₀) 2 μ) atTop (𝓝 0))
    (hgc : Tendsto (fun n => eLpNorm (g n - g₀) 2 μ) atTop (𝓝 0)) :
    (∀ᶠ n in atTop, Integrable (fun a => f n a * g n a) μ) ∧
      Integrable (fun a => f₀ a * g₀ a) μ ∧
      Tendsto (fun n => ∫ a, f n a * g n a ∂μ) atTop (𝓝 (∫ a, f₀ a * g₀ a ∂μ)) := by
  classical
  have memf := eventually_memLp_of_tendsto_eLpNorm_sub f f₀ hf₀ hfc
  have memg := eventually_memLp_of_tendsto_eLpNorm_sub g g₀ hg₀ hgc
  obtain ⟨F, hF⟩ : ∃ F : ℕ → Lp ℝ 2 μ, ∀ n (h : MemLp (f n) 2 μ), F n = h.toLp (f n) :=
    ⟨fun n => if h : MemLp (f n) 2 μ then h.toLp (f n) else 0, fun n h => dite_eq_left h⟩
  obtain ⟨G, hG⟩ : ∃ G : ℕ → Lp ℝ 2 μ, ∀ n (h : MemLp (g n) 2 μ), G n = h.toLp (g n) :=
    ⟨fun n => if h : MemLp (g n) 2 μ then h.toLp (g n) else 0, fun n h => dite_eq_left h⟩
  have tF := tendsto_toLp_of_tendsto_eLpNorm_sub f f₀ hf₀ F hF memf hfc
  have tG := tendsto_toLp_of_tendsto_eLpNorm_sub g g₀ hg₀ G hG memg hgc
  refine ⟨(memf.and memg).mono fun n h => integrable_mul_of_memLp_two h.1 h.2,
    integrable_mul_of_memLp_two hf₀ hg₀, ?_⟩
  rw [integral_mul_eq_inner hf₀ hg₀]
  refine (tF.inner tG).congr' ?_
  filter_upwards [memf, memg] with n h1 h2
  rw [hF n h1, hG n h2, integral_mul_eq_inner h1 h2]

/-- For `h` of period one in time, the integral of the positive part of `h` over `[-N, N] × B_R` is
at most `2N` times that over `[0, 1] × B_R`. Here `N` is a natural number and `B_R` is the closed
ball of radius `R` about the origin of `ℝ³`. -/
theorem lintegral_box_le (h : ℝ → Space → ℝ) (hp : IsTimePeriodic h) (N : ℕ) (R : ℝ) :
    ∫⁻ z in Icc (-(N : ℝ)) N ×ˢ Metric.closedBall (0 : Space) R, ENNReal.ofReal (h z.1 z.2) ≤
      2 * (N : ℝ≥0∞) * periodBallLIntegral R h := by
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  refine (lintegral_prod_le _).trans ?_
  unfold periodBallLIntegral
  exact lintegral_Icc_nat_le_of_periodic
    (H := fun σ => ∫⁻ y in Metric.closedBall (0 : Space) R, ENNReal.ofReal (h σ y))
    (fun σ => by simp only [hp σ]) N

theorem sq_inner_le {M : ℝ} {a b : Space} (hb : ‖b‖ ≤ M) :
    ‖inner ℝ a b‖ ^ 2 ≤ M ^ 2 * ‖a‖ ^ 2 := by
  have h1 : ‖inner ℝ a b‖ ≤ ‖a‖ * M :=
    (norm_inner_le_norm a b).trans (mul_le_mul_of_nonneg_left hb (norm_nonneg a))
  calc ‖inner ℝ a b‖ ^ 2 ≤ (‖a‖ * M) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ = M ^ 2 * ‖a‖ ^ 2 := by ring

theorem lintegral_inner_le {α : Type*} [MeasurableSpace α] {μ : Measure α} (u w : α → Space)
    {M : ℝ} (hM : ∀ z, ‖w z‖ ≤ M) :
    ∫⁻ z, ENNReal.ofReal (‖inner ℝ (u z) (w z)‖ ^ 2) ∂μ ≤
      ENNReal.ofReal (M ^ 2) * ∫⁻ z, ENNReal.ofReal (‖u z‖ ^ 2) ∂μ := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun z => ?_
  rw [← ENNReal.ofReal_mul (sq_nonneg M)]
  exact ENNReal.ofReal_le_ofReal (sq_inner_le (hM z))

/-- If `|w| ≤ M`, then `∫ |⟨u, w⟩ - ⟨v, w⟩|² ≤ M² ∫ |u - v|²`. -/
theorem lintegral_inner_sub_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (u v w : α → Space) {M : ℝ} (hM : ∀ z, ‖w z‖ ≤ M) :
    ∫⁻ z, ENNReal.ofReal (‖inner ℝ (u z) (w z) - inner ℝ (v z) (w z)‖ ^ 2) ∂μ ≤
      ENNReal.ofReal (M ^ 2) * ∫⁻ z, ENNReal.ofReal (‖u z - v z‖ ^ 2) ∂μ := by
  have h := lintegral_inner_le (μ := μ) (fun z => u z - v z) w hM
  simpa only [inner_sub_left] using h


end Internal.HeldLimitProducts

namespace Internal.HeldLimit

open Internal.HeldLimitProducts

/-- If `sₙ → s₀` and `cₙ → c₀` locally, then `∫ sₙ ⟨cₙ, φ⟩ → ∫ s₀ ⟨c₀, φ⟩` for every test field `φ`.
The functions are measurable and of period one in time, `s₀` and `c₀` are square integrable over a
period times every ball, and the convergence is in `L²` of a period times every ball. The proof
encloses the support of `φ` in a box `[-N, N] × B_R`, bounds integrals over the box by `2N` times
those over a period times `B_R` (`lintegral_box_le`), and applies `tendsto_integral_mul_of_eLpNorm`
to `sₙ` and `⟨cₙ, φ⟩` on the box. -/
theorem scalar_product_integral_tendsto (s : ℕ → ℝ → Space → ℝ) (c : ℕ → ℝ → Space → Space)
    (s₀ : ℝ → Space → ℝ) (c₀ : ℝ → Space → Space)
    (hs : ∀ n, AEStronglyMeasurable (fun z : ℝ × Space => s n z.1 z.2) volume)
    (hc : ∀ n, AEStronglyMeasurable (fun z : ℝ × Space => c n z.1 z.2) volume)
    (hs₀ : AEStronglyMeasurable (fun z : ℝ × Space => s₀ z.1 z.2) volume)
    (hc₀ : AEStronglyMeasurable (fun z : ℝ × Space => c₀ z.1 z.2) volume)
    (hps : ∀ n, IsTimePeriodic (s n)) (hpc : ∀ n, IsTimePeriodic (c n))
    (hps₀ : IsTimePeriodic s₀) (hpc₀ : IsTimePeriodic c₀)
    (hfs : ∀ R > 0, periodBallLIntegral R (fun σ y => ‖s₀ σ y‖ ^ 2) < ⊤)
    (hfc : ∀ R > 0, periodBallLIntegral R (fun σ y => ‖c₀ σ y‖ ^ 2) < ⊤)
    (hcs : ∀ R > 0, Tendsto (fun n => periodBallLIntegral R
      (fun σ y => ‖s n σ y - s₀ σ y‖ ^ 2)) atTop (𝓝 0))
    (hcc : ∀ R > 0, Tendsto (fun n => periodBallLIntegral R
      (fun σ y => ‖c n σ y - c₀ σ y‖ ^ 2)) atTop (𝓝 0))
    (φ : ℝ → Space → Space) (hφ : IsSpaceTimeTestField φ) :
    (∀ᶠ n in atTop, Integrable (fun z : ℝ × Space => s n z.1 z.2 * inner ℝ (c n z.1 z.2) (φ z.1 z.2))) ∧
    Integrable (fun z : ℝ × Space => s₀ z.1 z.2 * inner ℝ (c₀ z.1 z.2) (φ z.1 z.2)) ∧
    Tendsto (fun n => ∫ z : ℝ × Space, s n z.1 z.2 * inner ℝ (c n z.1 z.2) (φ z.1 z.2)) atTop
      (𝓝 (∫ z : ℝ × Space, s₀ z.1 z.2 * inner ℝ (c₀ z.1 z.2) (φ z.1 z.2))) := by
  have hcont : Continuous (fun z : ℝ × Space => φ z.1 z.2) := hφ.1.continuous
  obtain ⟨M, hM⟩ := hcont.bounded_above_of_compact_support hφ.2.1
  obtain ⟨r, hr⟩ := hφ.2.1.isCompact.isBounded.subset_closedBall (0 : ℝ × Space)
  obtain ⟨N, hN⟩ : ∃ N : ℕ, r ≤ N := ⟨⌈r⌉₊, Nat.le_ceil r⟩
  obtain ⟨R, hR0, hrR⟩ : ∃ R : ℝ, 0 < R ∧ r ≤ R :=
    ⟨max r 1, lt_max_of_lt_right one_pos, le_max_left _ _⟩
  obtain ⟨K, hKeq⟩ : ∃ K : Set (ℝ × Space), K = Icc (-(N : ℝ)) N ×ˢ Metric.closedBall (0 : Space) R :=
    ⟨_, rfl⟩
  have hK : ∀ z : ℝ × Space, z ∉ K → φ z.1 z.2 = 0 := by
    intro z hz
    by_contra hne
    have h1 : z ∈ Metric.closedBall (0 : ℝ × Space) r := hr (subset_tsupport _ hne)
    rw [mem_closedBall_zero_iff] at h1
    have h2 : |z.1| ≤ r := by
      have h3 := norm_fst_le z
      rw [Real.norm_eq_abs] at h3
      linarith
    have h4 : ‖z.2‖ ≤ r := (norm_snd_le z).trans h1
    apply hz
    rw [hKeq]
    exact ⟨⟨by linarith [neg_abs_le z.1], by linarith [le_abs_self z.1]⟩,
      mem_closedBall_zero_iff.2 (by linarith)⟩
  have hbox : ∀ h : ℝ → Space → ℝ, IsTimePeriodic h →
      ∫⁻ z in K, ENNReal.ofReal (h z.1 z.2) ≤ 2 * (N : ℝ≥0∞) * periodBallLIntegral R h := by
    intro h hp
    rw [hKeq]
    exact lintegral_box_le h hp N R
  have hgm : ∀ u : ℝ → Space → Space,
      AEStronglyMeasurable (fun z : ℝ × Space => u z.1 z.2) volume →
      AEStronglyMeasurable (fun z : ℝ × Space => inner ℝ (u z.1 z.2) (φ z.1 z.2))
        (volume.restrict K) :=
    fun u hu => (hu.inner hcont.aestronglyMeasurable).restrict
  have bs₀ : ∫⁻ z in K, ENNReal.ofReal (‖s₀ z.1 z.2‖ ^ 2) < ⊤ :=
    lt_of_le_of_lt (hbox (fun σ y => ‖s₀ σ y‖ ^ 2) (fun σ y => by simp only [hps₀ σ y]))
      (two_mul_natCast_mul_lt_top N (hfs R hR0))
  have bc₀ : ∫⁻ z in K, ENNReal.ofReal (‖c₀ z.1 z.2‖ ^ 2) < ⊤ :=
    lt_of_le_of_lt (hbox (fun σ y => ‖c₀ σ y‖ ^ 2) (fun σ y => by simp only [hpc₀ σ y]))
      (two_mul_natCast_mul_lt_top N (hfc R hR0))
  have hmf₀ : MemLp (fun z : ℝ × Space => s₀ z.1 z.2) 2 (volume.restrict K) :=
    memLp_two_of_lintegral_lt_top hs₀.restrict bs₀
  have hmg₀ : MemLp (fun z : ℝ × Space => inner ℝ (c₀ z.1 z.2) (φ z.1 z.2)) 2
      (volume.restrict K) :=
    memLp_two_of_lintegral_lt_top (hgm c₀ hc₀)
      (lt_of_le_of_lt (lintegral_inner_le (fun z : ℝ × Space => c₀ z.1 z.2)
        (fun z : ℝ × Space => φ z.1 z.2) hM) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top bc₀))
  have tS : Tendsto (fun n => eLpNorm ((fun z : ℝ × Space => s n z.1 z.2) -
      (fun z : ℝ × Space => s₀ z.1 z.2)) 2 (volume.restrict K)) atTop (𝓝 0) := by
    refine tendsto_eLpNorm_sub_of_lintegral (fun n (z : ℝ × Space) => s n z.1 z.2)
      (fun z : ℝ × Space => s₀ z.1 z.2) (fun n => (hs n).restrict) hs₀.restrict ?_
    have hu := ENNReal.Tendsto.const_mul (hcs R hR0)
      (Or.inr (two_mul_natCast_mul_lt_top (P := 1) N ENNReal.one_lt_top).ne)
    rw [mul_zero, mul_one] at hu
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu (fun _ => zero_le)
      (fun n => hbox (fun σ y => ‖s n σ y - s₀ σ y‖ ^ 2)
        (fun σ y => by simp only [hps n σ y, hps₀ σ y]))
  have tC : Tendsto (fun n => eLpNorm ((fun z : ℝ × Space => inner ℝ (c n z.1 z.2) (φ z.1 z.2)) -
      (fun z : ℝ × Space => inner ℝ (c₀ z.1 z.2) (φ z.1 z.2))) 2 (volume.restrict K)) atTop
      (𝓝 0) := by
    refine tendsto_eLpNorm_sub_of_lintegral
      (fun n (z : ℝ × Space) => inner ℝ (c n z.1 z.2) (φ z.1 z.2))
      (fun z : ℝ × Space => inner ℝ (c₀ z.1 z.2) (φ z.1 z.2))
      (fun n => hgm (c n) (hc n)) (hgm c₀ hc₀) ?_
    have hu := ENNReal.Tendsto.const_mul (hcc R hR0)
      (Or.inr (ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := M ^ 2))
        (two_mul_natCast_mul_lt_top (P := 1) N ENNReal.one_lt_top)).ne)
    rw [mul_zero, mul_one] at hu
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu (fun _ => zero_le)
      (fun n => ?_)
    refine (lintegral_inner_sub_le (fun z : ℝ × Space => c n z.1 z.2)
      (fun z : ℝ × Space => c₀ z.1 z.2) (fun z : ℝ × Space => φ z.1 z.2) hM).trans ?_
    rw [mul_assoc]
    gcongr
    exact hbox (fun σ y => ‖c n σ y - c₀ σ y‖ ^ 2)
      (fun σ y => by simp only [hpc n σ y, hpc₀ σ y])
  have key := tendsto_integral_mul_of_eLpNorm (μ := volume.restrict K)
    (fun n (z : ℝ × Space) => s n z.1 z.2)
    (fun n (z : ℝ × Space) => inner ℝ (c n z.1 z.2) (φ z.1 z.2))
    (fun z : ℝ × Space => s₀ z.1 z.2) (fun z : ℝ × Space => inner ℝ (c₀ z.1 z.2) (φ z.1 z.2))
    (fun n => (hs n).restrict) (fun n => hgm (c n) (hc n)) hmf₀ hmg₀ tS tC
  have hsupp : ∀ (a : ℝ → Space → ℝ) (b : ℝ → Space → Space),
      Function.support (fun z : ℝ × Space => a z.1 z.2 * inner ℝ (b z.1 z.2) (φ z.1 z.2)) ⊆ K := by
    intro a b z hz
    by_contra hzK
    apply hz
    simp only [hK z hzK, inner_zero_right, mul_zero]
  have hint : ∀ (a : ℝ → Space → ℝ) (b : ℝ → Space → Space),
      ∫ z in K, a z.1 z.2 * inner ℝ (b z.1 z.2) (φ z.1 z.2) =
        ∫ z : ℝ × Space, a z.1 z.2 * inner ℝ (b z.1 z.2) (φ z.1 z.2) := by
    intro a b
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_
    simp only [hK z hz, inner_zero_right, mul_zero]
  refine ⟨key.1.mono fun n h => (integrableOn_iff_integrable_of_support_subset (hsupp _ _)).1 h,
    (integrableOn_iff_integrable_of_support_subset (hsupp _ _)).1 key.2.1, ?_⟩
  have t := key.2.2.congr fun n => hint (s n) (c n)
  rwa [hint s₀ c₀] at t

end Internal.HeldLimit

end Breakdown.Cert
