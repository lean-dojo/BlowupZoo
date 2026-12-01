/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import Euler.Analysis.Lp.Translation
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.MeasureTheory.Function.L2Space
import Questions.NavierStokes

/-!
# Averages of translates in `L²(ℝ³)`

## Motivation

Do the averages `∫ p(z) u(· + z) dz` of the translates of a square-integrable function tend to
zero when the weight `p` spreads out, that is, when its mass stays bounded and its supremum
tends to zero? This is a module of general lemmas. `NavierStokes/Hypo/SmallOrder.lean` uses
them for the long jumps of the fractional Laplacian as its exponent tends to zero. The theorems
there answer the questions `unforced` (from Hou's second question) and `perturbation` (Hou's
first question), thought experiment `hypo` (the order of the dissipation).

## The idea

The correlation `⟨u(· + h), v⟩` of two square-integrable functions tends to zero as the shift
`h` tends to infinity. The functions that are smooth with compact support are dense, and the
translate of such a function by a long vector has support disjoint from that of another. The
square of the norm of an average is a double integral of correlations,

`‖∫ p(z) u(· + z) dz‖₂² = ∫∫ p(z) p(z') ⟨u(· + z - z'), u⟩ dz' dz`,

and the inner integral is split at `|z - z'| = R`. The near part is small when the supremum of
the weight is small, because the ball of radius `R` has a fixed volume. The far part is small
because the correlations decay. A finite net carries the limit from one function to a totally
bounded set of functions.

In Lean, for a weight `p` on `ℝ³` and `u` in `L²(ℝ³; H)`, `H` a real Hilbert space, the average
of the translates of `u` with the weight `p` is the Bochner integral `∫ p(z) u(· + z) dz` in
`L²` (the convolution of `u` with the reflection of `p`). The integrand is integrable for an
integrable weight (`integrable_smul_translation`), and the norm of the average is at most
`(∫ |p|) ‖u‖₂` (`norm_integral_smul_translation_le`); these two statements hold for values in a
real normed space. The weights are real and may change sign. The index type and the filter of
a family are arbitrary, and the hypotheses on the family are needed eventually along the
filter only. The mass of the weights need not tend to zero. The proofs use no Fourier
transform and no pointwise representative of an average.

## Main results

* **general lemma** `NavierStokes.Hypo.tendsto_integral_smul_translation`: for every `u` in
  `L²(ℝ³; H)`, `H` a real Hilbert space, and every family of weights `p i` along a filter `l`
  that are eventually integrable with `∫ |p i| ≤ m` for one constant `m` and `|p i| ≤ b i`
  almost everywhere, where `b i → 0`: the averages `∫ p i(z) u(· + z) dz` tend to zero in `L²`.
* **general lemma** `NavierStokes.Hypo.eventually_norm_integral_smul_translation_le`: for such a
  family, every totally bounded set `s` of `L²(ℝ³; H)` and every `η > 0`: eventually
  `‖∫ p i(z) v(· + z) dz‖₂ ≤ η` for all `v` in `s` at once. For a compact space `K` and a
  continuous `w : K → L²` the set `range w` is totally bounded.
* **general lemma** `NavierStokes.Hypo.tendsto_inner_translation`: for all `u`, `v` in `L²(ℝ³; H)`,
  `H` a real inner product space, `⟨u(· + h), v⟩ → 0` as `h → ∞` (along the cocompact filter).
* **general lemma** `NavierStokes.Hypo.norm_integral_smul_translation_sq_le`: if `p` is integrable,
  `|p| ≤ b` almost everywhere, `∫ |p| ≤ m`, and `|⟨u(· + h), u⟩| ≤ ω` for `|h| > R`, then
  `‖∫ p(z) u(· + z) dz‖₂² ≤ m (b ‖u‖₂² |B_R| + m ω)`, with `|B_R|` the volume of the closed
  ball of radius `R`.

## Relations

Used here: the translations `EulerLpTranslation.translation` of
`Euler/Analysis/Lp/Translation.lean`, which are isometries of `L²` and continuous in the
shift, and the density of the smooth functions with compact support in `L²`
(`MeasureTheory.Lp.dense_hasCompactSupport_contDiff` of Mathlib). The module uses nothing else
of this repository but the attribute `answers` of `Questions.NavierStokes`.

Inside the module: `NavierStokes.Hypo.tendsto_integral_smul_translation` follows from
`NavierStokes.Hypo.norm_integral_smul_translation_sq_le` and
`NavierStokes.Hypo.tendsto_inner_translation`.
`NavierStokes.Hypo.eventually_norm_integral_smul_translation_le` follows from that limit at the
points of a finite net and from `NavierStokes.Hypo.norm_integral_smul_translation_le`.

Used later: `NavierStokes/Hypo/FracLaplacian.lean` uses
`NavierStokes.Hypo.integrable_smul_translation` in
`NavierStokes.Hypo.levyIntegral_of_integrable`. `NavierStokes/Hypo/SmallOrder.lean` applies
`NavierStokes.Hypo.eventually_norm_integral_smul_translation_le` to the long jumps of a kernel
divided by their mass (`NavierStokes.Hypo.eventually_norm_smul_levyIntegral_sub_le`). From that
estimate come `NavierStokes.Hypo.eventually_sqrt_wordEnergy_levy_le`,
`NavierStokes.Hypo.exists_gradient_gt_of_farMass_le` and
`NavierStokes.Hypo.exists_gradient_gt_of_small_order`.

## What stays open

The convergence is on each `u` and on totally bounded sets, not in the operator norm of `L²`:
for probability densities `p` the operators `u ↦ ∫ p(z) u(· + z) dz` have norm one on `L²`. No
rate is proved: `NavierStokes.Hypo.tendsto_inner_translation` gives no rate for the decay of
the correlations. The statements are for `ℝ³` only.
-/

noncomputable section

open Set Filter MeasureTheory InnerProductSpace EulerLpTranslation Metric
open scoped Topology Real

namespace NavierStokes.Hypo

private local instance : NormedAddCommGroup ℝ^3 := inferInstance
private local instance : NormedSpace ℝ ℝ^3 := inferInstance

/-! ### Averages of translates: integrability and the operator bound -/

section Normed

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- For an integrable weight `p` and `u` in `L²`, the function `z ↦ p(z) u(· + z)` with values
in `L²` is integrable. -/
theorem integrable_smul_translation {p : ℝ^3 → ℝ} (hp : Integrable p) (u : L2Space V) :
    Integrable (fun z ↦ p z • translation z u) := by
  refine (hp.norm.mul_const ‖u‖).mono'
    (hp.aestronglyMeasurable.smul (translation_continuous u).aestronglyMeasurable)
    (Eventually.of_forall fun z ↦ ?_)
  rw [norm_smul, LinearIsometry.norm_map]

/-- `‖∫ p(z) u(· + z) dz‖₂ ≤ (∫ |p|) ‖u‖₂`, for every weight `p` and every `u` in `L²`. -/
theorem norm_integral_smul_translation_le (p : ℝ^3 → ℝ) (u : L2Space V) :
    ‖∫ z, p z • translation z u‖ ≤ (∫ z, |p z|) * ‖u‖ := by
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  rw [← integral_mul_const]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  simp only [norm_smul, LinearIsometry.norm_map, Real.norm_eq_abs]

end Normed

/-! ### Decay of the correlations of translates -/

section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- If two functions vanish outside the balls of radii `r` and `r'` about the origin, the
translate of the first by a vector longer than `r + r'` is orthogonal to the second in `L²`. -/
private theorem inner_translation_eq_zero {f f' : L2Space H} {g g' : ℝ^3 → H}
    (hf : f =ᵐ[volume] g) (hf' : f' =ᵐ[volume] g') {r r' : ℝ} (hg : ∀ x, r < ‖x‖ → g x = 0)
    (hg' : ∀ x, r' < ‖x‖ → g' x = 0) {h : ℝ^3} (hh : r + r' < ‖h‖) :
    ⟪translation h f, f'⟫_ℝ = 0 := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [translation_ae h f,
    (measurePreserving_add_right (volume : Measure ℝ^3) h).quasiMeasurePreserving.ae hf, hf']
    with x h1 h2 h3
  rw [h1, h2, h3, Pi.zero_apply]
  by_cases hx : r' < ‖x‖
  · rw [hg' x hx, inner_zero_right]
  · have hxh : r < ‖x + h‖ := by
      have hn := norm_add_le (x + h) (-x)
      rw [add_neg_cancel_comm, norm_neg] at hn
      linarith [not_lt.mp hx]
    rw [hg _ hxh, inner_zero_left]

/-- **Correlations of translates decay.** For all `u`, `v` in `L²(ℝ³; H)`, `H` a real inner
product space, `⟨u(· + h), v⟩ → 0` as `h → ∞`, along the cocompact filter of `ℝ³`.

Why it matters: this decay makes an average of translates with a spread weight small
(`norm_integral_smul_translation_sq_le`).
Proof idea: approximate `u` and `v` in `L²` by smooth functions with compact support. The
translate of one by a vector longer than the sum of the radii of the two supports is orthogonal
to the other, and the two errors of the approximation are bounded by the Cauchy–Schwarz
inequality. -/
theorem tendsto_inner_translation (u v : L2Space H) :
    Tendsto (fun h : ℝ^3 ↦ ⟪translation h u, v⟫_ℝ) (cocompact ℝ^3) (𝓝 0) := by
  -- the smooth functions with compact support are dense in `L²`
  have hD := MeasureTheory.Lp.dense_hasCompactSupport_contDiff (E := ℝ^3) (F := H)
    (μ := (volume : Measure ℝ^3)) (p := 2) (by norm_num)
  -- a function with compact support vanishes outside a ball about the origin
  have hrad {g : ℝ^3 → H} (hg : HasCompactSupport g) : ∃ r : ℝ, ∀ x, r < ‖x‖ → g x = 0 := by
    obtain ⟨r, hr⟩ := hg.isCompact.isBounded.subset_closedBall (0 : ℝ^3)
    refine ⟨r, fun x hx ↦ image_eq_zero_of_notMem_tsupport fun hxs ↦ ?_⟩
    have := hr hxs
    rw [mem_closedBall, dist_zero_right] at this
    exact (not_lt_of_ge this) hx
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  -- a tolerance `δ ≤ 1` with `δ (‖u‖₂ + ‖v‖₂ + 1) < ε`
  set N := ‖u‖ + ‖v‖ + 1 with hN
  have hNpos : 0 < N := by positivity
  set δ := min 1 (ε / (2 * N)) with hδ
  have hδpos : 0 < δ := lt_min one_pos (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδε : δ * N < ε := by
    have h1 : δ * N ≤ ε / (2 * N) * N := mul_le_mul_of_nonneg_right (min_le_right _ _) hNpos.le
    have h2 : ε / (2 * N) * N = ε / 2 := by field_simp
    linarith
  -- approximate `u` and `v` within `δ` by classes `f`, `f'` of functions with compact support
  obtain ⟨f, ⟨g, hfg, hgc, -⟩, hf⟩ := hD.exists_dist_lt u hδpos
  obtain ⟨f', ⟨g', hfg', hgc', -⟩, hf'⟩ := hD.exists_dist_lt v hδpos
  obtain ⟨r, hr⟩ := hrad hgc
  obtain ⟨r', hr'⟩ := hrad hgc'
  -- for a shift longer than the sum of the two radii the translate of `f` is orthogonal to `f'`
  refine mem_of_superset (isCompact_closedBall (0 : ℝ^3) (r + r')).compl_mem_cocompact
    fun h hh ↦ ?_
  have hh' : r + r' < ‖h‖ := by
    rw [mem_compl_iff, mem_closedBall, dist_zero_right, not_le] at hh
    exact hh
  have h0 := inner_translation_eq_zero hfg hfg' hr hr' hh'
  -- so the correlation of `u` and `v` is the sum of the two errors of the approximation
  have key : ⟪translation h u, v⟫_ℝ =
      ⟪translation h (u - f), v⟫_ℝ + ⟪translation h f, v - f'⟫_ℝ := by
    rw [map_sub, inner_sub_left, inner_sub_right, h0]
    ring
  -- each error is at most `δ` times a norm, by the Cauchy–Schwarz inequality
  rw [dist_eq_norm] at hf hf'
  have hfn : ‖f‖ ≤ ‖u‖ + 1 := by
    have := norm_sub_norm_le f u
    rw [norm_sub_rev] at this
    linarith
  have h1 : |⟪translation h (u - f), v⟫_ℝ| ≤ δ * ‖v‖ := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [LinearIsometry.norm_map]
    exact mul_le_mul_of_nonneg_right hf.le (norm_nonneg _)
  have h2 : |⟪translation h f, v - f'⟫_ℝ| ≤ (‖u‖ + 1) * δ := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [LinearIsometry.norm_map]
    exact mul_le_mul hfn hf'.le (norm_nonneg _) (by positivity)
  change dist ⟪translation h u, v⟫_ℝ 0 < ε
  rw [Real.dist_eq, sub_zero, key]
  have h3 := abs_add_le ⟪translation h (u - f), v⟫_ℝ ⟪translation h f, v - f'⟫_ℝ
  have h4 : δ * ‖v‖ + (‖u‖ + 1) * δ = δ * N := by rw [hN]; ring
  linarith

/-! ### Averages of translates with a spread weight -/

variable [CompleteSpace H]

/-- **Averages of translates.** Let `p` be an integrable weight on `ℝ³` with `|p| ≤ b` almost
everywhere and `∫ |p| ≤ m`, and let `u` be in `L²(ℝ³; H)` with `|⟨u(· + h), u⟩| ≤ ω` for all
`|h| > R`. Then
`‖∫ p(z) u(· + z) dz‖₂² ≤ m (b ‖u‖₂² |B_R| + m ω)`, with `|B_R|` the volume of the closed ball of
radius `R`. Here `H` is a real Hilbert space.

Why it matters: this is the quantitative step behind the two limits of this module. The
supremum `b` of the weight controls the pairs of jumps `z`, `z'` with `|z - z'| ≤ R`, and the
level `ω` of the correlations controls the other pairs.
Proof idea: the square of the norm is `∫∫ p(z) p(z') ⟨u(· + z - z'), u⟩ dz' dz`. The inner
integral is split at `|z - z'| = R`. -/
theorem norm_integral_smul_translation_sq_le {p : ℝ^3 → ℝ} {b m R ω : ℝ} (hp : Integrable p)
    (hb : ∀ᵐ z, |p z| ≤ b) (hm : ∫ z, |p z| ≤ m) (u : L2Space H)
    (hω : ∀ h : ℝ^3, R < ‖h‖ → |⟪translation h u, u⟫_ℝ| ≤ ω) :
    ‖∫ z, p z • translation z u‖ ^ 2 ≤
      m * (b * ‖u‖ ^ 2 * (volume (closedBall (0 : ℝ^3) R)).toReal + m * ω) := by
  have hint := integrable_smul_translation hp u
  have hb0 : 0 ≤ b := by
    obtain ⟨z, hz⟩ := hb.exists
    exact (abs_nonneg _).trans hz
  have hm0 : 0 ≤ m := (integral_nonneg fun z ↦ abs_nonneg (p z)).trans hm
  have hω0 : 0 ≤ ω := by
    obtain ⟨h, hh⟩ := NormedSpace.exists_lt_norm ℝ (ℝ^3) R
    exact (abs_nonneg _).trans (hω h hh)
  set P := ∫ z, p z • translation z u with hP
  set vol := (volume (closedBall (0 : ℝ^3) R)).toReal with hvol
  have hvol0 : 0 ≤ vol := ENNReal.toReal_nonneg
  have hB0 : 0 ≤ b * ‖u‖ ^ 2 * vol + m * ω := by positivity
  -- the correlation of two translates is the correlation at the difference
  have hc (z z' : ℝ^3) :
      ⟪translation z u, translation z' u⟫_ℝ = ⟪translation (z - z') u, u⟫_ℝ := by
    rw [← (translation z').inner_map_map (translation (z - z') u) u, translation_add,
      add_sub_cancel]
  -- the bound for the inner integral: the near part by the sup of the weight, the far part
  -- by the decay of the correlation
  have hin (z : ℝ^3) : |⟪P, translation z u⟫_ℝ| ≤ b * ‖u‖ ^ 2 * vol + m * ω := by
    have hball : Integrable ((closedBall z R).indicator fun _ : ℝ^3 ↦ b * ‖u‖ ^ 2) :=
      (integrableOn_const measure_closedBall_lt_top.ne).integrable_indicator
        measurableSet_closedBall
    have hg : Integrable (fun z' : ℝ^3 ↦
        (closedBall z R).indicator (fun _ ↦ b * ‖u‖ ^ 2) z' + |p z'| * ω) :=
      hball.add (hp.abs.mul_const ω)
    have hle : ‖∫ z', ⟪translation z u, p z' • translation z' u⟫_ℝ‖ ≤
        ∫ z', ((closedBall z R).indicator (fun _ ↦ b * ‖u‖ ^ 2) z' + |p z'| * ω) := by
      refine norm_integral_le_of_norm_le hg ?_
      filter_upwards [hb] with z' hz'
      rw [inner_smul_right, hc, Real.norm_eq_abs, abs_mul]
      by_cases hzz : z' ∈ closedBall z R
      · rw [indicator_of_mem hzz]
        have h1 : |⟪translation (z - z') u, u⟫_ℝ| ≤ ‖u‖ ^ 2 := by
          refine (abs_real_inner_le_norm _ _).trans_eq ?_
          rw [LinearIsometry.norm_map, sq]
        have h2 := mul_le_mul hz' h1 (abs_nonneg _) hb0
        have h3 := mul_nonneg (abs_nonneg (p z')) hω0
        linarith
      · rw [indicator_of_notMem hzz, zero_add]
        refine mul_le_mul_of_nonneg_left (hω _ ?_) (abs_nonneg _)
        rw [mem_closedBall, dist_eq_norm, not_le] at hzz
        rwa [norm_sub_rev]
    rw [integral_inner hint, Real.norm_eq_abs, real_inner_comm] at hle
    refine hle.trans ?_
    rw [integral_add hball (hp.abs.mul_const ω),
      integral_indicator_const _ measurableSet_closedBall, integral_mul_const, measureReal_def,
      Measure.addHaar_closedBall_center, smul_eq_mul, ← hvol]
    have := mul_le_mul_of_nonneg_right hm hω0
    linarith
  calc ‖P‖ ^ 2 = ⟪P, P⟫_ℝ := (real_inner_self_eq_norm_sq P).symm
    _ = ∫ z, ⟪P, p z • translation z u⟫_ℝ := (integral_inner hint P).symm
    _ ≤ ∫ z, |p z| * (b * ‖u‖ ^ 2 * vol + m * ω) := by
        refine integral_mono (hint.const_inner P) (hp.abs.mul_const _) fun z ↦ ?_
        change ⟪P, p z • translation z u⟫_ℝ ≤ |p z| * (b * ‖u‖ ^ 2 * vol + m * ω)
        rw [inner_smul_right]
        exact (le_abs_self _).trans ((abs_mul _ _).trans_le
          (mul_le_mul_of_nonneg_left (hin z) (abs_nonneg _)))
    _ = (∫ z, |p z|) * (b * ‖u‖ ^ 2 * vol + m * ω) := integral_mul_const _ _
    _ ≤ m * (b * ‖u‖ ^ 2 * vol + m * ω) := mul_le_mul_of_nonneg_right hm hB0

/-- **Averages of translates along a spreading family tend to zero.** Let `p i` be weights on
`ℝ³`, indexed along a filter `l`, that are eventually integrable with `∫ |p i| ≤ m` for one
constant `m` and `|p i| ≤ b i` almost everywhere, where `b i → 0`. Then for every `u` in
`L²(ℝ³; H)`, `H` a real Hilbert space, the averages `∫ p i(z) u(· + z) dz` tend to zero in `L²`.

Why it matters: the long jumps of a kernel whose far mass dominates, divided by their mass, are
such a family. So their average of translates is negligible, and the jump operator divided by
its far mass is close to the identity (`NavierStokes/Hypo/SmallOrder.lean`).
Proof idea: `norm_integral_smul_translation_sq_le` with a radius `R` beyond which the
correlations of `u` are below a small level (`tendsto_inner_translation`). The term of the
pairs of jumps at a distance at most `R` tends to zero with `b i`. -/
@[answers unforced : lemma]
theorem tendsto_integral_smul_translation {ι : Type*} {l : Filter ι} {p : ι → ℝ^3 → ℝ}
    {b : ι → ℝ} {m : ℝ} (hp : ∀ᶠ i in l, Integrable (p i))
    (hb : ∀ᶠ i in l, ∀ᵐ z, |p i z| ≤ b i) (hm : ∀ᶠ i in l, ∫ z, |p i z| ≤ m)
    (hb0 : Tendsto b l (𝓝 0)) (u : L2Space H) :
    Tendsto (fun i ↦ ∫ z, p i z • translation z u) l (𝓝 0) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  have hm0 : 0 ≤ m := by
    obtain ⟨i, hi⟩ := hm.exists
    exact (integral_nonneg fun z ↦ abs_nonneg _).trans hi
  refine NormedAddGroup.tendsto_nhds_zero.mpr fun ε hε ↦ ?_
  -- a correlation level `ω` with `m² ω ≤ ε²/2`, and its radius
  set ω := ε ^ 2 / (2 * (m ^ 2 + 1)) with hω
  have hωpos : 0 < ω := by positivity
  have hωm : (m ^ 2 + 1) * ω = ε ^ 2 / 2 := by
    rw [hω]
    field_simp
  obtain ⟨R, hR⟩ : ∃ R : ℝ, ∀ h : ℝ^3, R < ‖h‖ → |⟪translation h u, u⟫_ℝ| ≤ ω := by
    have hev := Metric.tendsto_nhds.mp (tendsto_inner_translation u u) ω hωpos
    rw [← Metric.cobounded_eq_cocompact] at hev
    obtain ⟨R, -, hR⟩ :=
      (Metric.hasBasis_cobounded_compl_closedBall (0 : ℝ^3)).eventually_iff.mp hev
    refine ⟨R, fun h hh ↦ ?_⟩
    have hmem : h ∈ (closedBall (0 : ℝ^3) R)ᶜ := by
      rw [mem_compl_iff, mem_closedBall, dist_zero_right, not_le]
      exact hh
    have := hR hmem
    rw [Real.dist_eq, sub_zero] at this
    exact this.le
  set vol := (volume (closedBall (0 : ℝ^3) R)).toReal with hvol
  have hsmall : ∀ᶠ i in l, b i * (m * ‖u‖ ^ 2 * vol) < ε ^ 2 / 2 := by
    have := hb0.mul_const (m * ‖u‖ ^ 2 * vol)
    rw [zero_mul] at this
    exact this.eventually_lt_const (by positivity)
  filter_upwards [hp, hb, hm, hsmall] with i hpi hbi hmi hi
  have hsq := norm_integral_smul_translation_sq_le hpi hbi hmi u hR
  rw [← hvol] at hsq
  have hlt : ‖∫ z, p i z • translation z u‖ ^ 2 < ε ^ 2 := by nlinarith
  exact lt_of_pow_lt_pow_left₀ 2 hε.le hlt

/-- **Averages of translates along a spreading family tend to zero uniformly on totally bounded
sets.** Let `p i` be weights on `ℝ³`, indexed along a filter `l`, that are eventually integrable
with `∫ |p i| ≤ m` for one constant `m` and `|p i| ≤ b i` almost everywhere, where `b i → 0`. Then
for every totally bounded set `s` of `L²(ℝ³; H)` (for example the image of a compact space under
a continuous map) and every `η > 0`, eventually `‖∫ p i(z) v(· + z) dz‖₂ ≤ η` for all `v` in `s`
at once. Here `H` is a real Hilbert space.

Why it matters: the paths of smooth fields in the comparison theorems of this folder have
compact ranges in `L²`, and the estimate is needed at all times of a path at once.
Proof idea: a finite net of `s`, the limit `tendsto_integral_smul_translation` at each point
of the net, and the bound `(∫ |p i|) ‖v - w‖₂` for the distance to the net
(`norm_integral_smul_translation_le`). -/
theorem eventually_norm_integral_smul_translation_le {ι : Type*} {l : Filter ι}
    {p : ι → ℝ^3 → ℝ} {b : ι → ℝ} {m : ℝ} (hp : ∀ᶠ i in l, Integrable (p i))
    (hb : ∀ᶠ i in l, ∀ᵐ z, |p i z| ≤ b i) (hm : ∀ᶠ i in l, ∫ z, |p i z| ≤ m)
    (hb0 : Tendsto b l (𝓝 0)) {s : Set (L2Space H)} (hs : TotallyBounded s) {η : ℝ}
    (hη : 0 < η) : ∀ᶠ i in l, ∀ v ∈ s, ‖∫ z, p i z • translation z v‖ ≤ η := by
  rcases l.eq_or_neBot with rfl | hl
  · exact eventually_bot
  have hm0 : 0 ≤ m := by
    obtain ⟨i, hi⟩ := hm.exists
    exact (integral_nonneg fun z ↦ abs_nonneg _).trans hi
  -- a finite net of mesh `δ` with `(m + 1) δ = η/2`
  set δ := η / (2 * (m + 1)) with hδ
  have hδpos : 0 < δ := by positivity
  have hδm : (m + 1) * δ = η / 2 := by
    rw [hδ]
    field_simp
  obtain ⟨t, ht, hst⟩ := Metric.totallyBounded_iff.mp hs δ hδpos
  have hnet : ∀ᶠ i in l, ∀ w ∈ t, ‖∫ z, p i z • translation z w‖ < η / 2 :=
    (eventually_all_finite ht).mpr fun w _ ↦ NormedAddGroup.tendsto_nhds_zero.mp
      (tendsto_integral_smul_translation hp hb hm hb0 w) (η / 2) (by positivity)
  filter_upwards [hp, hm, hnet] with i hpi hmi hi v hv
  obtain ⟨w, hw, hvw⟩ := mem_iUnion₂.mp (hst hv)
  rw [mem_ball, dist_eq_norm] at hvw
  have hsplit : ∫ z, p i z • translation z v =
      (∫ z, p i z • translation z (v - w)) + ∫ z, p i z • translation z w := by
    rw [← integral_add (integrable_smul_translation hpi _) (integrable_smul_translation hpi _)]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    change p i z • translation z v = p i z • translation z (v - w) + p i z • translation z w
    rw [← smul_add, ← map_add, sub_add_cancel]
  rw [hsplit]
  have h1 := norm_integral_smul_translation_le (p i) (v - w)
  have h2 : (∫ z, |p i z|) * ‖v - w‖ ≤ m * δ :=
    mul_le_mul hmi hvw.le (norm_nonneg _) hm0
  have h3 := hi w hw
  have h4 := norm_add_le (∫ z, p i z • translation z (v - w)) (∫ z, p i z • translation z w)
  linarith

end Hilbert

end NavierStokes.Hypo
