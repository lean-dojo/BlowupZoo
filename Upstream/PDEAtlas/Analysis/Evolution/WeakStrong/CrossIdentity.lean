/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.MeasureTheory.Function.L2Space
public import Upstream.PDEAtlas.Analysis.Evolution.Time.TwoTimeProductRule
public import Upstream.PDEAtlas.Analysis.Evolution.WeakStrong.CriticalBound
public import Upstream.PDEAtlas.Analysis.MeasureTheory.Lp.Translation
public import Upstream.PDEAtlas.Analysis.SpecialFunctions.Pow.YoungAbsorption

/-!
# The cross identity of a weak solution and a solution in the critical class

## Motivation

Let `u` and `v` be weak solutions of `∂ₜ (ι u) + A u + B(u, u) = 0`, and let `u` lie in the
critical class of Prodi and Serrin (the condition (1.3) of Hou, Wang and Yang,
arXiv:2509.25116v3, p. 2). Formally

`d/dt ⟨ι u, ι v⟩ = g(u)(v) + g(v)(u)`, `g(e) = -(A e + B(e, e))`.

The weak solution `v` is not regular enough to be a test function, and its time derivative
`g(v)` is only integrable with values in the dual of the energy space. Is the identity true?

## The idea

It is, between almost all pairs of times. The integrated equations of
`IsWeakSolution.ae_inner_eq` give the increments of `p = ⟨ι u, ι v⟩` in the two-time form of
`exists_forall_sub_eq_intervalIntegral_diagonal`, with the kernels `A(s, τ) = g(u(s))(v(τ))` and
`B(s, τ) = g(v(s))(u(τ))`. The critical bound makes both kernels continuous in mean across the
diagonal. For `A`: on `K` the functional `g(u(s))` has a square integrable norm
(`CriticalBound.abs_quadraticDual_le_strongWeight`), and `v` is in `L²(E)`, where translation
is continuous. For `B`: `g(v(s))` is paired with the increment of `u`, which is small in
`L²(E)` and in `L^{2/(1-α)}(X)`, against weights in `L²` and in the dual exponent
`L^{2/(1+α)}` (`CriticalBound.abs_quadraticDual_le_weakWeight`).

## Main results

* `IsWeakSolution.exists_cross_identity` (**all** pairs of a weak solution and a weak solution
  in the critical class, with any two data; for a nonnegative form `a`, a form `b` that is
  skew on `K` with the critical bound for `0 < α < 1` and `C ≥ 0`, a second countable space
  `E` and a test set whose span is dense in `K`): the two diagonals `g(u)(v)` and
  `g(v)(u)` are integrable on `(0, T)`, and there is a set `L` of full measure in `(0, T)` with
  `⟨ι u(d), ι v(d)⟩ - ⟨ι u(c), ι v(c)⟩ = ∫_c^d (g(u)(v) + g(v)(u))` for all `c ≤ d` in `L`.

## Relations

Uses the staged `exists_forall_sub_eq_intervalIntegral_diagonal`,
`tendsto_lintegral_mul_enorm_comp_add_sub`, `IsWeakSolution.ae_inner_eq` and the two bounds of
`CriticalBound`. PDEAtlas's `HasGelfandWeakTimeDerivativeOn.cross_energy_identity` is the
identity when both derivatives are in `L²(V*)`; a Leray–Hopf solution of the Navier–Stokes
equations has its derivative in `L^{4/3}(V*)` only. Used by `ae_eq_of_isWeakSolution`.

## What stays open

The identity holds between the points of a set of full measure; that `t ↦ ⟨ι u(t), ι v(t)⟩`
has a continuous version is not proved. The identity from the initial time, with `⟨u₀, v₀⟩`
in place of the value at `c`, is `IsWeakSolution.ae_inner_eq_inner_add`; it needs the energy
inequality and is in the module of the uniqueness theorem.
-/

@[expose] public section

open MeasureTheory Set Filter Function PDE.Analysis
open scoped ENNReal Topology

namespace PDE.Analysis.Evolution.WeakStrong

set_option linter.missingDocs true

variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [NormedAddCommGroup X] [NormedSpace ℝ X]
  {ι : E →L[ℝ] H} {a : E →L[ℝ] E →L[ℝ] ℝ} {b : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ}
  {K : Submodule ℝ E} {R : Submodule ℝ (E × X)} {𝒟 : Set E} {α C M T : ℝ} {u₀ v₀ : H}
  {u v : ℝ → E} {U : ℝ → X}

/-- A function `G : ℝ → [0, ∞]` that is dominated by a function tending to `0` at `0` is at
most `ε` on a short interval `[0, δ]`. -/
theorem exists_pos_forall_le_of_tendsto {F G : ℝ → ℝ≥0∞} (hF : Tendsto F (𝓝 0) (𝓝 0))
    (hG : ∀ ρ, G ρ ≤ F ρ) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ ρ ∈ Icc (0 : ℝ) δ, G ρ ≤ ε := by
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (ENNReal.tendsto_nhds_zero.mp hF ε hε)
  refine ⟨δ / 2, by positivity, fun ρ hρ ↦ (hG ρ).trans (hball ?_)⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hρ.1]
  linarith [hρ.2]

/-- The kernel `(s, τ) ↦ g(u(s))(v(τ))` of two strongly measurable paths is measurable. -/
theorem measurable_uncurry_quadraticDual (hum : StronglyMeasurable u)
    (hvm : StronglyMeasurable v) :
    Measurable (uncurry fun s τ ↦ quadraticDual a b (u s) (v τ)) := by
  have h1 : StronglyMeasurable fun z : ℝ × ℝ ↦ quadraticDual a b (u z.1) :=
    continuous_quadraticDual.comp_stronglyMeasurable (hum.comp_measurable measurable_fst)
  have h2 : StronglyMeasurable fun z : ℝ × ℝ ↦ v z.2 := hvm.comp_measurable measurable_snd
  exact (isBoundedBilinearMap_apply.continuous.comp_stronglyMeasurable
    (h1.prodMk h2)).measurable

omit [NormedSpace ℝ X] in
/-- The weight of a path with an `X`-valued companion is measurable. -/
theorem aestronglyMeasurable_strongWeight (hα0 : 0 ≤ α)
    (hum : AEStronglyMeasurable u volume) (hUm : AEStronglyMeasurable U volume) :
    AEStronglyMeasurable (fun s ↦ strongWeight a α C M (u s) (U s)) volume := by
  have h1 : Continuous fun p : E × X ↦ a p.1 p.1 :=
    (a.continuous.comp continuous_fst).clm_apply continuous_fst
  have h2 : Continuous fun p : E × X ↦ √(a p.1 p.1) ^ α :=
    (Real.continuous_rpow_const hα0).comp (Real.continuous_sqrt.comp h1)
  have h3 : Continuous fun p : E × X ↦ strongWeight a α C M p.1 p.2 :=
    (continuous_const.mul continuous_fst.norm).add
      (continuous_const.mul (continuous_snd.norm.mul h2))
  exact h3.comp_aestronglyMeasurable (hum.prodMk hUm)

/-- The weight of a path against the second norm is measurable. -/
theorem aestronglyMeasurable_weakWeight (hα0 : 0 ≤ α) (hvm : AEStronglyMeasurable v volume) :
    AEStronglyMeasurable (fun s ↦ weakWeight a α C M (v s)) volume := by
  have h1 : Continuous fun e : E ↦ a e e := a.continuous.clm_apply continuous_id
  have h2 : Continuous fun e : E ↦ weakWeight a α C M e :=
    continuous_const.mul
      ((Real.continuous_rpow_const (by linarith)).comp (Real.continuous_sqrt.comp h1))
  exact h2.comp_aestronglyMeasurable hvm

omit [NormedSpace ℝ X] in
/-- **The weight of a path in the critical class is square integrable.** For `u ∈ L²(E)` with
companion `U ∈ L^{2/(1-α)}(X)` and a nonnegative form `a`, the square of
`‖a‖ ‖u‖ + C M^{1-α} √‖a‖ ‖U‖ a(u, u)^{α/2}` is integrable: `‖U‖² a(u, u)^α` is at most
`‖U‖^{2/(1-α)} + a(u, u)`. -/
theorem integrable_strongWeight_sq (hα0 : 0 < α) (hα1 : α < 1) (ha : ∀ x, 0 ≤ a x x)
    (hum : AEStronglyMeasurable u volume) (hUm : AEStronglyMeasurable U volume)
    (hu2 : Integrable (fun s ↦ ‖u s‖ ^ 2) volume)
    (hUσ : Integrable (fun s ↦ ‖U s‖ ^ (2 / (1 - α))) volume) :
    Integrable (fun s ↦ strongWeight a α C M (u s) (U s) ^ 2) volume := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = C * M ^ (1 - α) * √‖a‖ := ⟨_, rfl⟩
  have hbound : Integrable (fun s ↦ 2 * ‖a‖ ^ 2 * ‖u s‖ ^ 2 +
      2 * c ^ 2 * (‖U s‖ ^ (2 / (1 - α)) + ‖a‖ * ‖u s‖ ^ 2)) volume :=
    (hu2.const_mul _).add ((hUσ.add (hu2.const_mul _)).const_mul _)
  refine hbound.mono' ((aestronglyMeasurable_strongWeight hα0.le hum hUm).pow 2)
    (Eventually.of_forall fun s ↦ ?_)
  have hY := Real.sq_mul_rpow_le hα0 hα1 (norm_nonneg (U s)) (ha (u s))
  have hsq : (‖U s‖ * √(a (u s) (u s)) ^ α) ^ 2 = ‖U s‖ ^ 2 * a (u s) (u s) ^ α := by
    rw [mul_pow, Real.rpow_pow_comm (Real.sqrt_nonneg _), Real.sq_sqrt (ha (u s))]
  have hY' : ‖U s‖ ^ 2 * a (u s) (u s) ^ α ≤ ‖U s‖ ^ (2 / (1 - α)) + ‖a‖ * ‖u s‖ ^ 2 :=
    hY.trans (add_le_add le_rfl (apply_self_le a (u s)))
  rw [Real.norm_of_nonneg (sq_nonneg _), strongWeight, ← hc]
  calc (‖a‖ * ‖u s‖ + c * (‖U s‖ * √(a (u s) (u s)) ^ α)) ^ 2
      ≤ 2 * (‖a‖ * ‖u s‖) ^ 2 + 2 * (c * (‖U s‖ * √(a (u s) (u s)) ^ α)) ^ 2 := by
        nlinarith [sq_nonneg (‖a‖ * ‖u s‖ - c * (‖U s‖ * √(a (u s) (u s)) ^ α))]
    _ = 2 * ‖a‖ ^ 2 * ‖u s‖ ^ 2 + 2 * c ^ 2 * (‖U s‖ ^ 2 * a (u s) (u s) ^ α) := by
        rw [mul_pow c, hsq]
        ring
    _ ≤ 2 * ‖a‖ ^ 2 * ‖u s‖ ^ 2 +
        2 * c ^ 2 * (‖U s‖ ^ (2 / (1 - α)) + ‖a‖ * ‖u s‖ ^ 2) := by gcongr

/-- **The weight against the second norm is in the dual exponent.** For `v ∈ L²(E)` and a
nonnegative form `a`, the power `2/(1+α)` of `C M^{1-α} a(v, v)^{(1+α)/2}` is a multiple of
`a(v, v)`, so it is integrable. -/
theorem integrable_weakWeight_rpow (hα0 : 0 ≤ α) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (ha : ∀ x, 0 ≤ a x x) (hvm : AEStronglyMeasurable v volume)
    (hv2 : Integrable (fun s ↦ ‖v s‖ ^ 2) volume) :
    Integrable (fun s ↦ weakWeight a α C M (v s) ^ (2 / (1 + α))) volume := by
  have hc0 : 0 ≤ C * M ^ (1 - α) := mul_nonneg hC (Real.rpow_nonneg hM _)
  have hbound : Integrable (fun s ↦ (C * M ^ (1 - α)) ^ (2 / (1 + α)) * (‖a‖ * ‖v s‖ ^ 2))
      volume := (hv2.const_mul _).const_mul _
  refine hbound.mono' (((Real.continuous_rpow_const (by positivity)).comp_aestronglyMeasurable
    (aestronglyMeasurable_weakWeight hα0 hvm))) (Eventually.of_forall fun s ↦ ?_)
  have h1 : (√(a (v s) (v s)) ^ (1 + α)) ^ (2 / (1 + α)) = a (v s) (v s) := by
    rw [← Real.rpow_mul (Real.sqrt_nonneg _), mul_div_cancel₀ _ (by linarith : 1 + α ≠ 0),
      Real.rpow_two, Real.sq_sqrt (ha (v s))]
  have h2 : 0 ≤ (C * M ^ (1 - α)) ^ (2 / (1 + α)) := Real.rpow_nonneg hc0 _
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (weakWeight_nonneg hC hM _) _), weakWeight,
    Real.mul_rpow hc0 (Real.rpow_nonneg (Real.sqrt_nonneg _) _), h1]
  exact mul_le_mul_of_nonneg_left (apply_self_le a (v s)) h2

/-- **The kernel of the strong solution is continuous in mean across the diagonal.** Here `u`
is in the critical class with companion `U`, `v ∈ L²(E)`, and both take values in `K`. The
integral over `(0, T)` of `|g(u(s))(v(s + ρ)) - g(u(s))(v(s))|` is at most the integral of the
weight of `u` times `‖v(s + ρ) - v(s)‖`, which tends to `0` with `ρ`. -/
theorem exists_delta_strong (hbR : CriticalBound ι a b K R α C)
    (hskew : ContinuousTrilinearForm.IsSkewInLastTwoOn b K) (hα0 : 0 < α) (hα1 : α < 1)
    (hC : 0 ≤ C) (hM : 0 ≤ M) (ha : ∀ x, 0 ≤ a x x) (hum : AEStronglyMeasurable u volume)
    (hUm : AEStronglyMeasurable U volume) (hu2 : Integrable (fun s ↦ ‖u s‖ ^ 2) volume)
    (hUσ : Integrable (fun s ↦ ‖U s‖ ^ (2 / (1 - α))) volume)
    (hKu : ∀ᵐ s ∂volume, u s ∈ K) (hRu : ∀ᵐ s ∂volume, (u s, U s) ∈ R)
    (hMu : ∀ᵐ s ∂volume, ‖ι (u s)‖ ≤ M) (hKv : ∀ᵐ s ∂volume, v s ∈ K)
    (hv2 : MemLp v 2 volume) :
    ∀ ε : ℝ≥0∞, 0 < ε → ∃ δ > (0 : ℝ), ∀ ρ ∈ Icc (0 : ℝ) δ, ∫⁻ s in Ioo 0 T,
      ‖quadraticDual a b (u s) (v (s + ρ)) - quadraticDual a b (u s) (v s)‖ₑ ≤ ε := by
  intro ε hε
  have hpp : (2 : ℝ).HolderConjugate 2 :=
    Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have hv2' : MemLp v (ENNReal.ofReal 2) volume := by rwa [ENNReal.ofReal_ofNat]
  have hw0 : ∀ s, 0 ≤ strongWeight a α C M (u s) (U s) := fun s ↦
    strongWeight_nonneg hC hM _ _
  have hmE : AEMeasurable (fun s ↦ ENNReal.ofReal (strongWeight a α C M (u s) (U s)))
      (volume.restrict (Ioo 0 T)) :=
    (aestronglyMeasurable_strongWeight hα0.le hum hUm).aemeasurable.ennreal_ofReal.restrict
  have hfin : ∫⁻ s in Ioo 0 T,
      ENNReal.ofReal (strongWeight a α C M (u s) (U s)) ^ (2 : ℝ) ≠ ∞ := by
    have h1 : ∀ s, ENNReal.ofReal (strongWeight a α C M (u s) (U s)) ^ (2 : ℝ) =
        ENNReal.ofReal (strongWeight a α C M (u s) (U s) ^ 2) := fun s ↦ by
      rw [ENNReal.ofReal_rpow_of_nonneg (hw0 s) (by norm_num), Real.rpow_two]
    simp only [h1]
    exact ((lintegral_mono' Measure.restrict_le_self le_rfl).trans_lt
      (integrable_strongWeight_sq hα0 hα1 ha hum hUm hu2 hUσ).lintegral_lt_top).ne
  refine exists_pos_forall_le_of_tendsto
    (tendsto_lintegral_mul_enorm_comp_add_sub hpp hv2' hmE hfin) (fun ρ ↦ ?_) hε
  have hKvρ : ∀ᵐ s ∂volume, v (s + ρ) ∈ K :=
    (measurePreserving_add_right volume ρ).quasiMeasurePreserving.tendsto_ae.eventually hKv
  refine lintegral_mono_ae (ae_restrict_of_ae ?_)
  filter_upwards [hKu, hRu, hMu, hKv, hKvρ] with s h1 h2 h3 h4 h5
  have hb := hbR.abs_quadraticDual_le_strongWeight hskew hα1.le hC h1 h2 h3 (K.sub_mem h5 h4)
  calc ‖quadraticDual a b (u s) (v (s + ρ)) - quadraticDual a b (u s) (v s)‖ₑ
      = ENNReal.ofReal |quadraticDual a b (u s) (v (s + ρ) - v s)| := by
        rw [map_sub, Real.eNorm_eq_ofReal_abs]
    _ ≤ ENNReal.ofReal (strongWeight a α C M (u s) (U s) * ‖v (s + ρ) - v s‖) :=
        ENNReal.ofReal_le_ofReal hb
    _ = ENNReal.ofReal (strongWeight a α C M (u s) (U s)) * ‖v (s + ρ) - v s‖ₑ := by
        rw [ENNReal.ofReal_mul (hw0 s), ofReal_norm]

/-- **The kernel of the weak solution is continuous in mean across the diagonal.** Here `v`
is in `L²(E)` with values in `K`, and `u ∈ L²(E)` has the companion `U ∈ L^{2/(1-α)}(X)`. The
integral over `(0, T)` of `|g(v(s))(u(s - ρ)) - g(v(s))(u(s))|` is at most the integral of
`‖a‖ ‖v(s)‖ ‖u(s - ρ) - u(s)‖` plus the integral of the weight of `v` times
`‖U(s - ρ) - U(s)‖`, and both tend to `0` with `ρ`. -/
theorem exists_delta_weak (hbR : CriticalBound ι a b K R α C) (hα0 : 0 < α) (hα1 : α < 1)
    (hC : 0 ≤ C) (hM : 0 ≤ M) (ha : ∀ x, 0 ≤ a x x) (hvm : AEStronglyMeasurable v volume)
    (hv2 : Integrable (fun s ↦ ‖v s‖ ^ 2) volume) (hKv : ∀ᵐ s ∂volume, v s ∈ K)
    (hMv : ∀ᵐ s ∂volume, ‖ι (v s)‖ ≤ M) (hRu : ∀ᵐ s ∂volume, (u s, U s) ∈ R)
    (hu2 : MemLp u 2 volume) (hUσ : MemLp U (ENNReal.ofReal (2 / (1 - α))) volume) :
    ∀ ε : ℝ≥0∞, 0 < ε → ∃ δ > (0 : ℝ), ∀ ρ ∈ Icc (0 : ℝ) δ, ∫⁻ s in Ioo 0 T,
      ‖quadraticDual a b (v s) (u (s - ρ)) - quadraticDual a b (v s) (u s)‖ₑ ≤ ε := by
  intro ε hε
  have hpp : (2 : ℝ).HolderConjugate 2 :=
    Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have hppσ : (2 / (1 - α)).HolderConjugate (2 / (1 + α)) := by
    refine Real.holderConjugate_iff.mpr ⟨?_, ?_⟩
    · rw [lt_div_iff₀ (by linarith)]
      linarith
    · rw [inv_div, inv_div]
      ring
  have hu2' : MemLp u (ENNReal.ofReal 2) volume := by rwa [ENNReal.ofReal_ofNat]
  have hk0 : ∀ s, 0 ≤ weakWeight a α C M (v s) := fun s ↦ weakWeight_nonneg hC hM _
  -- the two weights
  have hm₁ : AEMeasurable (fun s ↦ ENNReal.ofReal (‖a‖ * ‖v s‖)) (volume.restrict (Ioo 0 T)) :=
    (hvm.norm.const_mul _).aemeasurable.ennreal_ofReal.restrict
  have hfin₁ : ∫⁻ s in Ioo 0 T, ENNReal.ofReal (‖a‖ * ‖v s‖) ^ (2 : ℝ) ≠ ∞ := by
    have h1 : ∀ s, ENNReal.ofReal (‖a‖ * ‖v s‖) ^ (2 : ℝ) =
        ENNReal.ofReal (‖a‖ ^ 2 * ‖v s‖ ^ 2) := fun s ↦ by
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), Real.rpow_two, mul_pow]
    simp only [h1]
    exact ((lintegral_mono' Measure.restrict_le_self le_rfl).trans_lt
      (hv2.const_mul _).lintegral_lt_top).ne
  have hm₂ : AEMeasurable (fun s ↦ ENNReal.ofReal (weakWeight a α C M (v s)))
      (volume.restrict (Ioo 0 T)) :=
    (aestronglyMeasurable_weakWeight hα0.le hvm).aemeasurable.ennreal_ofReal.restrict
  have hfin₂ : ∫⁻ s in Ioo 0 T,
      ENNReal.ofReal (weakWeight a α C M (v s)) ^ (2 / (1 + α)) ≠ ∞ := by
    have h1 : ∀ s, ENNReal.ofReal (weakWeight a α C M (v s)) ^ (2 / (1 + α)) =
        ENNReal.ofReal (weakWeight a α C M (v s) ^ (2 / (1 + α))) := fun s ↦
      ENNReal.ofReal_rpow_of_nonneg (hk0 s) (by positivity)
    simp only [h1]
    exact ((lintegral_mono' Measure.restrict_le_self le_rfl).trans_lt
      (integrable_weakWeight_rpow hα0.le hC hM ha hvm hv2).lintegral_lt_top).ne
  -- the two limits, along `-ρ`
  have t0 : Tendsto (fun ρ : ℝ ↦ -ρ) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg.tendsto (0 : ℝ))
  have hsum : Tendsto (fun ρ : ℝ ↦
      (∫⁻ s in Ioo 0 T, ENNReal.ofReal (‖a‖ * ‖v s‖) * ‖u (s + -ρ) - u s‖ₑ) +
        ∫⁻ s in Ioo 0 T, ENNReal.ofReal (weakWeight a α C M (v s)) * ‖U (s + -ρ) - U s‖ₑ)
      (𝓝 0) (𝓝 0) := by
    simpa using ((tendsto_lintegral_mul_enorm_comp_add_sub hpp hu2' hm₁ hfin₁).comp t0).add
      ((tendsto_lintegral_mul_enorm_comp_add_sub hppσ hUσ hm₂ hfin₂).comp t0)
  refine exists_pos_forall_le_of_tendsto hsum (fun ρ ↦ ?_) hε
  have hmeas : AEMeasurable (fun s ↦ ENNReal.ofReal (‖a‖ * ‖v s‖) * ‖u (s + -ρ) - u s‖ₑ)
      (volume.restrict (Ioo 0 T)) :=
    hm₁.mul ((hu2.aestronglyMeasurable.comp_measurePreserving
      (measurePreserving_add_right volume (-ρ))).sub hu2.aestronglyMeasurable).eNorm.restrict
  rw [← lintegral_add_left' hmeas]
  have hRρ : ∀ᵐ s ∂volume, (u (s + -ρ), U (s + -ρ)) ∈ R :=
    (measurePreserving_add_right volume (-ρ)).quasiMeasurePreserving.tendsto_ae.eventually hRu
  refine lintegral_mono_ae (ae_restrict_of_ae ?_)
  filter_upwards [hKv, hMv, hRu, hRρ] with s h1 h2 h3 h4
  have hp : (u (s + -ρ) - u s, U (s + -ρ) - U s) ∈ R := by simpa using R.sub_mem h4 h3
  have hb := hbR.abs_quadraticDual_le_weakWeight hα0.le hα1.le hC h1 h2 hp
  have hn1 : 0 ≤ ‖a‖ * ‖v s‖ := by positivity
  calc ‖quadraticDual a b (v s) (u (s - ρ)) - quadraticDual a b (v s) (u s)‖ₑ
      = ENNReal.ofReal |quadraticDual a b (v s) (u (s + -ρ) - u s)| := by
        rw [← sub_eq_add_neg, map_sub, Real.eNorm_eq_ofReal_abs]
    _ ≤ ENNReal.ofReal (‖a‖ * ‖v s‖ * ‖u (s + -ρ) - u s‖ +
          weakWeight a α C M (v s) * ‖U (s + -ρ) - U s‖) := ENNReal.ofReal_le_ofReal hb
    _ = ENNReal.ofReal (‖a‖ * ‖v s‖) * ‖u (s + -ρ) - u s‖ₑ +
          ENNReal.ofReal (weakWeight a α C M (v s)) * ‖U (s + -ρ) - U s‖ₑ := by
        rw [ENNReal.ofReal_add (mul_nonneg hn1 (norm_nonneg _))
          (mul_nonneg (hk0 s) (norm_nonneg _)), ENNReal.ofReal_mul hn1,
          ENNReal.ofReal_mul (hk0 s), ofReal_norm, ofReal_norm]

/-- **The diagonal of the strong kernel is integrable**: `|g(u)(v)| ≤ ½ (m² + ‖v‖²)` with the
weight `m` of `u`. -/
theorem integrable_quadraticDual_strong (hbR : CriticalBound ι a b K R α C)
    (hskew : ContinuousTrilinearForm.IsSkewInLastTwoOn b K) (hα0 : 0 < α) (hα1 : α < 1)
    (hC : 0 ≤ C) (ha : ∀ x, 0 ≤ a x x) (hum : AEStronglyMeasurable u volume)
    (hUm : AEStronglyMeasurable U volume) (hu2 : Integrable (fun s ↦ ‖u s‖ ^ 2) volume)
    (hUσ : Integrable (fun s ↦ ‖U s‖ ^ (2 / (1 - α))) volume)
    (hKu : ∀ᵐ s ∂volume, u s ∈ K) (hRu : ∀ᵐ s ∂volume, (u s, U s) ∈ R)
    (hMu : ∀ᵐ s ∂volume, ‖ι (u s)‖ ≤ M) (hKv : ∀ᵐ s ∂volume, v s ∈ K)
    (hvm : AEStronglyMeasurable v volume) (hv2 : Integrable (fun s ↦ ‖v s‖ ^ 2) volume) :
    Integrable (fun s ↦ quadraticDual a b (u s) (v s)) volume := by
  have hbound : Integrable (fun s ↦ 2⁻¹ * (strongWeight a α C M (u s) (U s) ^ 2 + ‖v s‖ ^ 2))
      volume := ((integrable_strongWeight_sq hα0 hα1 ha hum hUm hu2 hUσ).add hv2).const_mul _
  have hmeas : AEStronglyMeasurable (fun s ↦ quadraticDual a b (u s) (v s)) volume :=
    isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
      ((continuous_quadraticDual.comp_aestronglyMeasurable hum).prodMk hvm)
  refine hbound.mono' hmeas ?_
  filter_upwards [hKu, hRu, hMu, hKv] with s h1 h2 h3 h4
  have hb := hbR.abs_quadraticDual_le_strongWeight hskew hα1.le hC h1 h2 h3 h4
  rw [Real.norm_eq_abs]
  nlinarith [sq_nonneg (strongWeight a α C M (u s) (U s) - ‖v s‖)]

/-- **The diagonal of the weak kernel is integrable**:
`|g(v)(u)| ≤ ½ ‖a‖ (‖v‖² + ‖u‖²) + C M^{1-α} (‖U‖^{2/(1-α)} + a(v, v))`. -/
theorem integrable_quadraticDual_weak (hbR : CriticalBound ι a b K R α C) (hα0 : 0 < α)
    (hα1 : α < 1) (hC : 0 ≤ C) (hM : 0 ≤ M) (ha : ∀ x, 0 ≤ a x x)
    (hum : AEStronglyMeasurable u volume) (hu2 : Integrable (fun s ↦ ‖u s‖ ^ 2) volume)
    (hUσ : Integrable (fun s ↦ ‖U s‖ ^ (2 / (1 - α))) volume)
    (hRu : ∀ᵐ s ∂volume, (u s, U s) ∈ R) (hKv : ∀ᵐ s ∂volume, v s ∈ K)
    (hMv : ∀ᵐ s ∂volume, ‖ι (v s)‖ ≤ M) (hvm : AEStronglyMeasurable v volume)
    (hv2 : Integrable (fun s ↦ ‖v s‖ ^ 2) volume) :
    Integrable (fun s ↦ quadraticDual a b (v s) (u s)) volume := by
  have hc0 : 0 ≤ C * M ^ (1 - α) := mul_nonneg hC (Real.rpow_nonneg hM _)
  have hbound : Integrable (fun s ↦ 2⁻¹ * ‖a‖ * (‖v s‖ ^ 2 + ‖u s‖ ^ 2) +
      C * M ^ (1 - α) * (‖U s‖ ^ (2 / (1 - α)) + ‖a‖ * ‖v s‖ ^ 2)) volume :=
    ((hv2.add hu2).const_mul _).add ((hUσ.add (hv2.const_mul _)).const_mul _)
  have hmeas : AEStronglyMeasurable (fun s ↦ quadraticDual a b (v s) (u s)) volume :=
    isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
      ((continuous_quadraticDual.comp_aestronglyMeasurable hvm).prodMk hum)
  refine hbound.mono' hmeas ?_
  filter_upwards [hRu, hKv, hMv] with s h1 h2 h3
  have hb := hbR.abs_quadraticDual_le_weakWeight hα0.le hα1.le hC h2 h3 h1
  have hY := Real.mul_sqrt_rpow_le hα0 hα1 (norm_nonneg (U s)) (ha (v s))
  have hY' : ‖U s‖ * √(a (v s) (v s)) ^ (1 + α) ≤ ‖U s‖ ^ (2 / (1 - α)) + ‖a‖ * ‖v s‖ ^ 2 :=
    hY.trans (add_le_add le_rfl (apply_self_le a (v s)))
  have h4 : weakWeight a α C M (v s) * ‖U s‖ ≤
      C * M ^ (1 - α) * (‖U s‖ ^ (2 / (1 - α)) + ‖a‖ * ‖v s‖ ^ 2) := by
    rw [weakWeight, mul_assoc, mul_comm (√(a (v s) (v s)) ^ (1 + α))]
    exact mul_le_mul_of_nonneg_left hY' hc0
  have h5 : ‖a‖ * ‖v s‖ * ‖u s‖ ≤ 2⁻¹ * ‖a‖ * (‖v s‖ ^ 2 + ‖u s‖ ^ 2) := by
    nlinarith [mul_nonneg (norm_nonneg a) (sq_nonneg (‖v s‖ - ‖u s‖))]
  rw [Real.norm_eq_abs]
  linarith

/-- **The cross identity for normalized paths.** The conclusion of
`IsWeakSolution.exists_cross_identity` for two strongly measurable paths `u`, `v` on the line.
The hypotheses hold at almost every time of the line. Both paths have values in `K`, a common
bound `M` in the pivot space, are square integrable in `E` and have integrable prescribed
derivatives. The path `u` has the companion `U` in `L^{2/(1-α)}(X)`. Both satisfy the
integrated equation on `(0, T)`. The forms are as in the theorem: `a` nonnegative, `b` skew on
`K` with the critical bound, `0 < α < 1`, `C ≥ 0`. -/
theorem exists_cross_identity_of_stronglyMeasurable (hbR : CriticalBound ι a b K R α C)
    (hskew : ContinuousTrilinearForm.IsSkewInLastTwoOn b K) (hα0 : 0 < α) (hα1 : α < 1)
    (hC : 0 ≤ C) (hM : 0 ≤ M) (ha : ∀ x, 0 ≤ a x x) (hum : StronglyMeasurable u)
    (hvm : StronglyMeasurable v) (hUm : AEStronglyMeasurable U volume)
    (hu2 : Integrable (fun s ↦ ‖u s‖ ^ 2) volume) (hv2 : Integrable (fun s ↦ ‖v s‖ ^ 2) volume)
    (hUσ : Integrable (fun s ↦ ‖U s‖ ^ (2 / (1 - α))) volume)
    (hKu : ∀ᵐ s ∂volume, u s ∈ K) (hKv : ∀ᵐ s ∂volume, v s ∈ K)
    (hRu : ∀ᵐ s ∂volume, (u s, U s) ∈ R) (hMu : ∀ᵐ s ∂volume, ‖ι (u s)‖ ≤ M)
    (hMv : ∀ᵐ s ∂volume, ‖ι (v s)‖ ≤ M)
    (hgu : Integrable (fun s ↦ quadraticDual a b (u s)) volume)
    (hgv : Integrable (fun s ↦ quadraticDual a b (v s)) volume)
    (hSu : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ ψ ∈ K, inner ℝ (ι (u t)) (ι ψ) =
      inner ℝ u₀ (ι ψ) + ∫ s in (0 : ℝ)..t, quadraticDual a b (u s) ψ)
    (hSv : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ ψ ∈ K, inner ℝ (ι (v t)) (ι ψ) =
      inner ℝ v₀ (ι ψ) + ∫ s in (0 : ℝ)..t, quadraticDual a b (v s) ψ) :
    ∃ L : Set ℝ, (∀ᵐ t ∂volume.restrict (Ioo 0 T), t ∈ L) ∧ ∀ c ∈ L, ∀ d ∈ L, c ≤ d →
      inner ℝ (ι (u d)) (ι (v d)) - inner ℝ (ι (u c)) (ι (v c)) =
        ∫ s in c..d, (quadraticDual a b (u s) (v s) + quadraticDual a b (v s) (u s)) := by
  have h1α : 0 < 1 - α := by linarith
  have hσ : 0 < 2 / (1 - α) := by positivity
  -- the pairing is bounded, so locally integrable
  have hp : LocallyIntegrable (fun t ↦ inner ℝ (ι (u t)) (ι (v t))) volume := by
    have hm : AEStronglyMeasurable (fun t ↦ inner ℝ (ι (u t)) (ι (v t))) volume :=
      (ι.continuous.comp_aestronglyMeasurable hum.aestronglyMeasurable).inner
        (ι.continuous.comp_aestronglyMeasurable hvm.aestronglyMeasurable)
    refine (memLp_top_of_bound hm (M * M) ?_).locallyIntegrable le_top
    filter_upwards [hMu, hMv] with t h1 h2
    exact (norm_inner_le_norm _ _).trans (mul_le_mul h1 h2 (norm_nonneg _) hM)
  -- the times where both integrated equations hold
  have hS : ∀ᵐ t ∂volume.restrict (Ioo 0 T), t ∈ {t | u t ∈ K ∧ v t ∈ K ∧
      (∀ ψ ∈ K, inner ℝ (ι (u t)) (ι ψ) =
        inner ℝ u₀ (ι ψ) + ∫ s in (0 : ℝ)..t, quadraticDual a b (u s) ψ) ∧
      ∀ ψ ∈ K, inner ℝ (ι (v t)) (ι ψ) =
        inner ℝ v₀ (ι ψ) + ∫ s in (0 : ℝ)..t, quadraticDual a b (v s) ψ} := by
    filter_upwards [ae_restrict_of_ae hKu, ae_restrict_of_ae hKv, hSu, hSv] with t h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  have hu2' : MemLp u 2 volume :=
    (memLp_two_iff_integrable_sq_norm hum.aestronglyMeasurable).mpr hu2
  have hv2' : MemLp v 2 volume :=
    (memLp_two_iff_integrable_sq_norm hvm.aestronglyMeasurable).mpr hv2
  have hUσ' : MemLp U (ENNReal.ofReal (2 / (1 - α))) volume := by
    refine (integrable_norm_rpow_iff hUm (ENNReal.ofReal_pos.mpr hσ).ne'
      ENNReal.ofReal_ne_top).mp ?_
    rwa [ENNReal.toReal_ofReal hσ.le]
  refine exists_forall_sub_eq_intervalIntegral_diagonal
    (p := fun t ↦ inner ℝ (ι (u t)) (ι (v t))) (A := fun s τ ↦ quadraticDual a b (u s) (v τ))
    (B := fun s τ ↦ quadraticDual a b (v s) (u τ)) hp (measurable_uncurry_quadraticDual hum hvm)
    (measurable_uncurry_quadraticDual hvm hum) hS ?_
    (integrable_quadraticDual_strong hbR hskew hα0 hα1 hC ha hum.aestronglyMeasurable hUm hu2
      hUσ hKu hRu hMu hKv hvm.aestronglyMeasurable hv2).integrableOn
    (integrable_quadraticDual_weak hbR hα0 hα1 hC hM ha hum.aestronglyMeasurable hu2 hUσ hRu
      hKv hMv hvm.aestronglyMeasurable hv2).integrableOn
    (exists_delta_strong hbR hskew hα0 hα1 hC hM ha hum.aestronglyMeasurable hUm hu2 hUσ hKu
      hRu hMu hKv hv2')
    (exists_delta_weak hbR hα0 hα1 hC hM ha hvm.aestronglyMeasurable hv2 hKv hMv hRu hu2' hUσ')
  -- the increments of the pairing
  rintro t ⟨htu, -, hut, hvt⟩ t' ⟨-, htv', hut', hvt'⟩ -
  have iu : ∀ ψ : E, ∀ x y : ℝ,
      IntervalIntegrable (fun s ↦ quadraticDual a b (u s) ψ) volume x y := fun ψ _ _ ↦
    (hgu.apply_continuousLinearMap ψ).intervalIntegrable
  have iv : ∀ ψ : E, ∀ x y : ℝ,
      IntervalIntegrable (fun s ↦ quadraticDual a b (v s) ψ) volume x y := fun ψ _ _ ↦
    (hgv.apply_continuousLinearMap ψ).intervalIntegrable
  refine ⟨iu _ _ _, iv _ _ _, ?_⟩
  have e1 : inner ℝ (ι (u t')) (ι (v t')) - inner ℝ (ι (u t)) (ι (v t')) =
      ∫ s in t..t', quadraticDual a b (u s) (v t') := by
    rw [hut' (v t') htv', hut (v t') htv', add_sub_add_left_eq_sub]
    exact intervalIntegral.integral_interval_sub_left (iu _ _ _) (iu _ _ _)
  have e2 : inner ℝ (ι (u t)) (ι (v t')) - inner ℝ (ι (u t)) (ι (v t)) =
      ∫ s in t..t', quadraticDual a b (v s) (u t) := by
    rw [real_inner_comm (ι (v t')) (ι (u t)), real_inner_comm (ι (v t)) (ι (u t)),
      hvt' (u t) htu, hvt (u t) htu, add_sub_add_left_eq_sub]
    exact intervalIntegral.integral_interval_sub_left (iv _ _ _) (iv _ _ _)
  linarith

/-- **The cross identity of a weak solution and a solution in the critical class.** Let `u`
and `v` be weak solutions of `∂ₜ (ι u) + A u + B(u, u) = 0` on `(0, T)`, with any data. Let
`E` be second countable and the span of the test set `𝒟` dense in `K`. Let the form `a` be
nonnegative on the diagonal. Let the form `b` be skew on `K`, with the critical bound for
some `0 < α < 1` and `C ≥ 0`. Let `u` be in the critical class with
companion `U`. Then, with `g(e) = -(A e + B(e, e))`, the functions `g(u)(v)` and `g(v)(u)` are
integrable on `(0, T)`, and there is a set `L` of full measure in `(0, T)` with

`⟨ι u(d), ι v(d)⟩ - ⟨ι u(c), ι v(c)⟩ = ∫_c^d (g(u(s))(v(s)) + g(v(s))(u(s))) ds`

for all `c ≤ d` in `L`.

Why it matters: it is the product rule for `⟨ι u, ι v⟩` when `v` is not regular enough to be
a test function. Proof: replace the paths by strongly measurable ones that vanish outside
`(0, T)`, and apply `exists_cross_identity_of_stronglyMeasurable`. -/
theorem IsWeakSolution.exists_cross_identity [SecondCountableTopology E]
    (hu : IsWeakSolution ι a b K 𝒟 T u₀ u) (hv : IsWeakSolution ι a b K 𝒟 T v₀ v)
    (hdense : (K : Set E) ⊆ closure (Submodule.span ℝ 𝒟 : Set E))
    (hskew : ContinuousTrilinearForm.IsSkewInLastTwoOn b K) (ha : ∀ x, 0 ≤ a x x)
    (hbR : CriticalBound ι a b K R α C) (hα0 : 0 < α) (hα1 : α < 1) (hC : 0 ≤ C)
    (hcp : IsCriticalPath R T α u U) :
    IntegrableOn (fun s ↦ quadraticDual a b (u s) (v s)) (Ioo 0 T) ∧
    IntegrableOn (fun s ↦ quadraticDual a b (v s) (u s)) (Ioo 0 T) ∧
    ∃ L : Set ℝ, (∀ᵐ t ∂volume.restrict (Ioo 0 T), t ∈ L) ∧ ∀ c ∈ L, ∀ d ∈ L, c ≤ d →
      inner ℝ (ι (u d)) (ι (v d)) - inner ℝ (ι (u c)) (ι (v c)) =
        ∫ s in c..d, (quadraticDual a b (u s) (v s) + quadraticDual a b (v s) (u s)) := by
  have h1α : 0 < 1 - α := by linarith
  -- strongly measurable paths that vanish outside `(0, T)`
  obtain ⟨u', hu'def⟩ : ∃ u' : ℝ → E, u' = (Ioo 0 T).indicator (hu.aestronglyMeasurable.mk u) :=
    ⟨_, rfl⟩
  obtain ⟨v', hv'def⟩ : ∃ v' : ℝ → E, v' = (Ioo 0 T).indicator (hv.aestronglyMeasurable.mk v) :=
    ⟨_, rfl⟩
  obtain ⟨U', hU'def⟩ : ∃ U' : ℝ → X, U' = (Ioo 0 T).indicator U := ⟨_, rfl⟩
  have hum : StronglyMeasurable u' := by
    rw [hu'def]
    exact hu.aestronglyMeasurable.stronglyMeasurable_mk.indicator measurableSet_Ioo
  have hvm : StronglyMeasurable v' := by
    rw [hv'def]
    exact hv.aestronglyMeasurable.stronglyMeasurable_mk.indicator measurableSet_Ioo
  have huu : u' =ᵐ[volume.restrict (Ioo 0 T)] u := by
    filter_upwards [hu.aestronglyMeasurable.ae_eq_mk, ae_restrict_mem measurableSet_Ioo]
      with t ht htm
    rw [hu'def, indicator_of_mem htm]
    exact ht.symm
  have hvv : v' =ᵐ[volume.restrict (Ioo 0 T)] v := by
    filter_upwards [hv.aestronglyMeasurable.ae_eq_mk, ae_restrict_mem measurableSet_Ioo]
      with t ht htm
    rw [hv'def, indicator_of_mem htm]
    exact ht.symm
  have hUU : U' =ᵐ[volume.restrict (Ioo 0 T)] U := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t htm
    rw [hU'def, indicator_of_mem htm]
  have hu0 : ∀ s ∉ Ioo 0 T, u' s = 0 := fun s hs ↦ by rw [hu'def, indicator_of_notMem hs]
  have hv0 : ∀ s ∉ Ioo 0 T, v' s = 0 := fun s hs ↦ by rw [hv'def, indicator_of_notMem hs]
  have hU0 : ∀ s ∉ Ioo 0 T, U' s = 0 := fun s hs ↦ by rw [hU'def, indicator_of_notMem hs]
  have hw := hu.congr_ae huu
  have hx := hv.congr_ae hvv
  obtain ⟨Mu, hMu⟩ := hw.bound
  obtain ⟨Mv, hMv⟩ := hx.bound
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = max (max Mu Mv) 0 := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := hM ▸ le_max_right _ _
  -- the properties at almost every time of the line
  -- a property that holds on `(0, T)` and at the value off `(0, T)` holds on the line
  have hcompl : MeasurableSet (Ioo (0 : ℝ) T)ᶜ := measurableSet_Ioo.compl
  have hKu : ∀ᵐ s ∂volume, u' s ∈ K :=
    ae_of_ae_restrict_of_ae_restrict_compl _ hw.mem
      (ae_restrict_of_forall_mem hcompl fun s hs ↦ by rw [hu0 s hs]; exact K.zero_mem)
  have hKv : ∀ᵐ s ∂volume, v' s ∈ K :=
    ae_of_ae_restrict_of_ae_restrict_compl _ hx.mem
      (ae_restrict_of_forall_mem hcompl fun s hs ↦ by rw [hv0 s hs]; exact K.zero_mem)
  have hMu' : ∀ᵐ s ∂volume, ‖ι (u' s)‖ ≤ M :=
    ae_of_ae_restrict_of_ae_restrict_compl _
      (hMu.mono fun s hs ↦ hs.trans (hM ▸ (le_max_left _ _).trans (le_max_left _ _)))
      (ae_restrict_of_forall_mem hcompl fun s hs ↦ by
        rw [hu0 s hs, map_zero, norm_zero]; exact hM0)
  have hMv' : ∀ᵐ s ∂volume, ‖ι (v' s)‖ ≤ M :=
    ae_of_ae_restrict_of_ae_restrict_compl _
      (hMv.mono fun s hs ↦ hs.trans (hM ▸ (le_max_right _ _).trans (le_max_left _ _)))
      (ae_restrict_of_forall_mem hcompl fun s hs ↦ by
        rw [hv0 s hs, map_zero, norm_zero]; exact hM0)
  have hRu : ∀ᵐ s ∂volume, (u' s, U' s) ∈ R := by
    refine ae_of_ae_restrict_of_ae_restrict_compl (Ioo 0 T) ?_
      (ae_restrict_of_forall_mem hcompl fun s hs ↦ by
        rw [hu0 s hs, hU0 s hs]; exact R.zero_mem)
    filter_upwards [hcp.rel, huu, hUU] with s h1 h2 h3
    rw [h2, h3]
    exact h1
  have hu2 : Integrable (fun s ↦ ‖u' s‖ ^ 2) volume :=
    hw.integrable_sq.integrable_of_forall_notMem_eq_zero fun s hs ↦ by
      rw [hu0 s hs, norm_zero, zero_pow two_ne_zero]
  have hv2 : Integrable (fun s ↦ ‖v' s‖ ^ 2) volume :=
    hx.integrable_sq.integrable_of_forall_notMem_eq_zero fun s hs ↦ by
      rw [hv0 s hs, norm_zero, zero_pow two_ne_zero]
  have hUm : AEStronglyMeasurable U' volume := by
    rw [hU'def]
    exact (aestronglyMeasurable_indicator_iff measurableSet_Ioo).mpr hcp.aestronglyMeasurable
  have hUσ : Integrable (fun s ↦ ‖U' s‖ ^ (2 / (1 - α))) volume := by
    have h1 : IntegrableOn (fun s ↦ ‖U' s‖ ^ (2 / (1 - α))) (Ioo 0 T) :=
      hcp.integrable_rpow.congr (hUU.mono fun s hs ↦ by simp only [hs])
    exact h1.integrable_of_forall_notMem_eq_zero fun s hs ↦ by
      rw [hU0 s hs, norm_zero, Real.zero_rpow (by positivity)]
  -- through the indicator: Mathlib's `IntegrableOn.integrable_of_forall_notMem_eq_zero` does
  -- not elaborate for values in a dual space
  have hgu : Integrable (fun s ↦ quadraticDual a b (u' s)) volume := by
    have h := hw.integrableOn_quadraticDual.integrable_indicator measurableSet_Ioo
    rwa [indicator_eq_self.mpr fun s hs ↦ by_contra fun hsS ↦
      hs (by rw [hu0 s hsS, quadraticDual_zero])] at h
  have hgv : Integrable (fun s ↦ quadraticDual a b (v' s)) volume := by
    have h := hx.integrableOn_quadraticDual.integrable_indicator measurableSet_Ioo
    rwa [indicator_eq_self.mpr fun s hs ↦ by_contra fun hsS ↦
      hs (by rw [hv0 s hsS, quadraticDual_zero])] at h
  obtain ⟨L, hL, hid⟩ := exists_cross_identity_of_stronglyMeasurable hbR hskew hα0 hα1 hC hM0
    ha hum hvm hUm hu2 hv2 hUσ hKu hKv hRu hMu' hMv' hgu hgv (hw.ae_inner_eq hdense)
    (hx.ae_inner_eq hdense)
  refine ⟨?_, ?_, {t | t ∈ L ∧ u' t = u t ∧ v' t = v t ∧ t ∈ Ioo 0 T}, ?_, ?_⟩
  · refine ((integrable_quadraticDual_strong hbR hskew hα0 hα1 hC ha hum.aestronglyMeasurable
      hUm hu2 hUσ hKu hRu hMu' hKv hvm.aestronglyMeasurable hv2).integrableOn
        (s := Ioo 0 T)).congr ?_
    filter_upwards [huu, hvv] with s h1 h2
    simp only [h1, h2]
  · refine ((integrable_quadraticDual_weak hbR hα0 hα1 hC hM0 ha hum.aestronglyMeasurable hu2
      hUσ hRu hKv hMv' hvm.aestronglyMeasurable hv2).integrableOn (s := Ioo 0 T)).congr ?_
    filter_upwards [huu, hvv] with s h1 h2
    simp only [h1, h2]
  · filter_upwards [hL, huu, hvv, ae_restrict_mem measurableSet_Ioo] with t h1 h2 h3 h4
      using ⟨h1, h2, h3, h4⟩
  · rintro c ⟨hcL, hcu, hcv, hcm⟩ d ⟨hdL, hdu, hdv, hdm⟩ hcd
    rw [← hcu, ← hcv, ← hdu, ← hdv, hid c hcL d hdL hcd]
    have huu' : ∀ᵐ s ∂volume, s ∈ Ioo 0 T → u' s = u s :=
      (ae_restrict_iff' measurableSet_Ioo).mp huu
    have hvv' : ∀ᵐ s ∂volume, s ∈ Ioo 0 T → v' s = v s :=
      (ae_restrict_iff' measurableSet_Ioo).mp hvv
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [huu', hvv'] with s h1 h2 hs
    rw [uIoc_of_le hcd] at hs
    have hsm : s ∈ Ioo 0 T := ⟨hcm.1.trans hs.1, hs.2.trans_lt hdm.2⟩
    rw [h1 hsm, h2 hsm]

end PDE.Analysis.Evolution.WeakStrong
