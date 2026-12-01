/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertTorus.RegularStatements
public import NavierStokes.Unforced.Uniqueness.RegIdentifyAuxDivFree
public import PDE.Analysis.Complex.Definitions

/-!
# The velocity of a smooth element of `X` is the inverse Fourier transform of its symbol

For an element `x` of `X` with all homogeneous Sobolev norms finite, the velocity `velocity x`, an
element of `L⁶`, equals almost everywhere the field `physField (velSymbol x)` built from the
velocity symbol. `Breakdown.FarField.velocityOfSymbolOfWiener_holds` proves this proposition,
`VelocityOfSymbol`, if `HomWiener` holds. The proof cuts off the frequencies below `1/(n + 1)` and
lets `n` tend to infinity. `Breakdown.FarField.smoothFieldOfOrbit_holds` of
`NavierStokes.Unforced.CertTorus.SmoothFieldClosed` uses it, so that the smooth field of an orbit is
its velocity.

## Motivation

The space `Freq.X` holds the symbol of the gradient of a field, and `Freq.velocity x` is the
field of `x` as an element of `L⁶`. The regularity proof builds a smooth field
`physField (velSymbol x)` from an explicit integrable symbol. This module proves that the two
agree almost everywhere, so that the smooth field is the velocity of the orbit. It serves
`Breakdown.FarField.SmoothFieldOfOrbit`, a step of the proof that a weak profile is a profile,
for the torus statement of the cell layer (question `unforced`).

## The idea

Call `x` smooth if all its homogeneous Sobolev seminorms `∫ |ξ|^{2k} |x̂(ξ)|² dξ` are finite.
Almost everywhere `velSymbol x` is `x̂(ξ)/(2π|ξ|)`, and `HomWiener` makes it integrable for a
smooth `x`. Cut off the low frequencies: let `yₙ` have the symbol of `x` on `|ξ| ≥ 1/(n + 1)`
and zero elsewhere, and let `gₙ` have the symbol `x̂/(2π|ξ|)` there. Both are elements of `X`,
because the cutoff is bounded and even. `yₙ` is `2π|ξ|` times `gₙ` on the Fourier side, so the
velocity of `yₙ` is known. As `n` grows, `yₙ` tends to `x` in `X`, so the velocities converge
in `L⁶`; and `physField` of the cut symbol converges at every point, by dominated convergence.
The two limits agree almost everywhere.

## Main results

* **all** `Breakdown.FarField.velocityOfSymbolOfWiener_holds`: the proposition
  `VelocityOfSymbolOfWiener`: `HomWiener` implies `VelocityOfSymbol`, that is, for every `x`
  with `IsSmoothX x`, `velocity x` equals `physField (velSymbol x)` almost everywhere.
* **all** `Breakdown.FarField.Internal.VelocityOfSymbol.velocity_ae_physField`: the same
  statement for one `x`, with `HomWiener` as a hypothesis.
* **all** `Breakdown.FarField.Internal.VelocityOfSymbol.velSymbol_ae`: for every `x` in `X`,
  `velSymbol x ξ = (2π|ξ|)⁻¹ • symX x ξ` for almost every `ξ`.
* **all** `Breakdown.FarField.Internal.VelocityOfSymbol.integrable_velSymbol`: under
  `HomWiener`, `velSymbol x` is integrable for a smooth `x`.
* **all** `Breakdown.FarField.Internal.VelocityOfSymbol.tendsto_cut`: elements `yₙ` of `X`
  whose symbols are the symbol of `x` cut to `highFreq n` converge to `x` in `X`.
* **general lemma** `Breakdown.FarField.Internal.VelocityOfSymbol.physField_cut_tendsto`: for an
  integrable symbol `v`, `physField` of `v` cut to `highFreq n` converges to `physField v` at
  every point.

The other 9 public declarations define `highFreq n`, the set `1/(n + 1) ≤ ‖ξ‖`, and prove its
elementary properties, the conjugate symmetry and the orthogonality to `ξ` of the symbol of an
element of `X`, and the measurability of `velSymbol`.

## Relations

The propositions and `Breakdown.FarField.velSymbol` are defined in
`NavierStokes.Unforced.CertTorus.RegularStatements`. The module uses
`NavierStokes.Unforced.Uniqueness.RegIdentifyAuxDivFree`. The end theorem is one of the inputs
of `Breakdown.FarField.smoothFieldOfOrbit_holds` in
`NavierStokes.Unforced.CertTorus.SmoothFieldClosed`.

The module uses the shared lemma `Breakdown.Freq.exists_mul` of
`NavierStokes.Unforced.FreqTr.TestDense`.

## What stays open

The end theorem is an implication from `Breakdown.FarField.HomWiener`, which is proved in
`NavierStokes.Unforced.CertTorus.HomWiener`. The statement is for smooth elements of `X` only.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform

noncomputable section

namespace Breakdown.FarField

open Freq SmoothFlow

namespace Internal.VelocityOfSymbol

/-- For every `x` in `X`, `velSymbol x ξ = (2π|ξ|)⁻¹ • symX x ξ` for almost every `ξ`. -/
theorem velSymbol_ae (x : X) :
    velSymbol x =ᵐ[volume] fun ξ => ((2 * π * ‖ξ‖)⁻¹ : ℝ) • symX x ξ := by
  filter_upwards [symX_ae_sig x] with ξ e
  have hh : (1 / 2 : ℝ) • (symX x ξ + symX x ξ) = symX x ξ := by
    rw [← two_smul ℝ (symX x ξ), smul_smul]
    norm_num
  rw [velSymbol, e.1, hh, Breakdown.SmoothFlow.Internal.RegIdentifyDivFree.divFreeC_eq_sub, e.2, sub_zero]

theorem aestronglyMeasurable_velSymbol (x : X) : AEStronglyMeasurable (velSymbol x) volume := by
  have hm : Measurable fun ξ : Space => ((2 * π * ‖ξ‖)⁻¹ : ℝ) := by fun_prop
  exact (hm.aestronglyMeasurable.smul (Lp.aestronglyMeasurable (x : L2C))).congr
    (velSymbol_ae x).symm

/-- If `HomWiener` holds, `velSymbol x` is integrable for every `x` in `X` with `IsSmoothX x`, that
is, with `homSob k x` finite for every `k`. -/
theorem integrable_velSymbol (hW : HomWiener) {x : X} (hx : IsSmoothX x) :
    Integrable (velSymbol x) volume := by
  obtain ⟨C, hC⟩ := hW 0
  have hb := hC x
  simp only [pow_zero, ENNReal.ofReal_one, one_mul, zero_add] at hb
  refine ⟨aestronglyMeasurable_velSymbol x, ?_⟩
  unfold HasFiniteIntegral
  refine lt_of_le_of_lt hb (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_)
  exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) (ENNReal.add_lt_top.2 ⟨hx 0, hx 1⟩).ne

def highFreq (n : ℕ) : Set Space := {ξ | 1 / ((n : ℝ) + 1) ≤ ‖ξ‖}

theorem measurableSet_highFreq (n : ℕ) : MeasurableSet (highFreq n) :=
  measurableSet_le measurable_const measurable_norm

theorem pos_of_mem_highFreq {n : ℕ} {ξ : Space} (h : ξ ∈ highFreq n) : 0 < ‖ξ‖ :=
  lt_of_lt_of_le (by positivity) (h : 1 / ((n : ℝ) + 1) ≤ ‖ξ‖)

theorem neg_mem_highFreq (n : ℕ) (ξ : Space) : -ξ ∈ highFreq n ↔ ξ ∈ highFreq n := by
  show 1 / ((n : ℝ) + 1) ≤ ‖-ξ‖ ↔ 1 / ((n : ℝ) + 1) ≤ ‖ξ‖
  rw [norm_neg]

theorem eventually_mem_highFreq {ξ : Space} (hξ : ξ ≠ 0) : ∀ᶠ n in atTop, ξ ∈ highFreq n := by
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (norm_pos_iff.2 hξ)
  filter_upwards [eventually_ge_atTop N] with n hn
  exact le_trans (Nat.one_div_le_one_div hn) hN.le

theorem indicator_neg_highFreq (n : ℕ) (f : Space → ℝ) (hf : ∀ ζ, f (-ζ) = f ζ) (ξ : Space) :
    (highFreq n).indicator f (-ξ) = (highFreq n).indicator f ξ := by
  by_cases h : ξ ∈ highFreq n
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem ((neg_mem_highFreq n ξ).2 h), hf]
  · rw [Set.indicator_of_notMem h,
      Set.indicator_of_notMem (fun h' => h ((neg_mem_highFreq n ξ).1 h'))]

theorem abs_indicator_inv_le (n : ℕ) (ξ : Space) :
    |(highFreq n).indicator (fun ζ : Space => ((2 * π * ‖ζ‖)⁻¹ : ℝ)) ξ| ≤ (n : ℝ) + 1 := by
  by_cases h : ξ ∈ highFreq n
  · simp only [Set.indicator_of_mem h]
    have hp := pos_of_mem_highFreq h
    have hh : 1 / ((n : ℝ) + 1) ≤ ‖ξ‖ := h
    rw [abs_of_nonneg (by positivity)]
    calc (2 * π * ‖ξ‖)⁻¹ ≤ ‖ξ‖⁻¹ := inv_anti₀ hp (by nlinarith [Real.pi_gt_three])
      _ ≤ (n : ℝ) + 1 := by
        rw [inv_le_comm₀ hp (by positivity)]
        simpa [one_div] using hh
  · simp only [Set.indicator_of_notMem h, abs_zero]
    positivity

/-- Elements `y n` of `X` whose symbols are the symbol of `x` cut to `highFreq n` converge to `x` in
`X`. -/
theorem tendsto_cut (x : X) (y : ℕ → X)
    (hy : ∀ n, ((y n : L2C) : Space → Coef) =ᵐ[volume]
      fun ξ => (highFreq n).indicator (fun _ => (1 : ℝ)) ξ • (x : L2C) ξ) :
    Tendsto y atTop (𝓝 x) := by
  set s : Space → Coef := ((x : L2C) : Space → Coef) with hs
  have hd : ∀ n, (((x - y n : X) : L2C) : Space → Coef) =ᵐ[volume] (highFreq n)ᶜ.indicator s := by
    intro n
    have e0 : ((x - y n : X) : L2C) = (x : L2C) - (y n : L2C) := rfl
    rw [e0]
    filter_upwards [Lp.coeFn_sub (x : L2C) (y n : L2C), hy n] with ξ e1 e2
    rw [e1, Pi.sub_apply, e2]
    by_cases h : ξ ∈ highFreq n
    · rw [Set.indicator_of_mem h, Set.indicator_of_notMem (Set.notMem_compl_iff.2 h), one_smul,
        sub_self]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_mem (Set.mem_compl h), zero_smul, sub_zero]
  have hnorm : ∀ n, ‖y n - x‖ = (eLpNorm ((highFreq n)ᶜ.indicator s) 2 volume).toReal := by
    intro n
    rw [norm_sub_rev]
    change ‖((x - y n : X) : L2C)‖ = _
    rw [Lp.norm_def, eLpNorm_congr_ae (hd n)]
  have hs2 : eLpNorm s 2 volume < ⊤ := (Lp.memLp (x : L2C)).eLpNorm_lt_top
  have hsm : AEStronglyMeasurable s volume := Lp.aestronglyMeasurable (x : L2C)
  have hfin : ∫⁻ ξ, ‖s ξ‖ₑ ^ (2 : ℝ) ≠ ⊤ := by
    have := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top (p := 2) two_ne_zero
      ENNReal.ofNat_ne_top hs2
    simpa using this.ne
  have hlim : Tendsto (fun n => ∫⁻ ξ, ‖(highFreq n)ᶜ.indicator s ξ‖ₑ ^ (2 : ℝ)) atTop (𝓝 0) := by
    have h := tendsto_lintegral_of_dominated_convergence' (μ := volume)
      (fun ξ => ‖s ξ‖ₑ ^ (2 : ℝ)) (F := fun n ξ => ‖(highFreq n)ᶜ.indicator s ξ‖ₑ ^ (2 : ℝ))
      (f := fun _ => 0)
      (fun n => (((Lp.aestronglyMeasurable (x : L2C)).indicator
        (measurableSet_highFreq n).compl).eNorm).pow_const _)
      (fun n => Eventually.of_forall fun ξ =>
        ENNReal.rpow_le_rpow (eNorm_indicator_le_eNorm_self _ _) (by norm_num))
      hfin
      (by
        filter_upwards [Measure.ae_ne volume 0] with ξ hξ
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_mem_highFreq hξ] with n hn
        rw [Set.indicator_of_notMem (Set.notMem_compl_iff.2 hn), eNorm_zero,
          ENNReal.zero_rpow_of_pos (by norm_num)])
    simpa using h
  have hL : Tendsto (fun n => eLpNorm ((highFreq n)ᶜ.indicator s) 2 volume) atTop (𝓝 0) := by
    have e : ∀ n, eLpNorm ((highFreq n)ᶜ.indicator s) 2 volume =
        (∫⁻ ξ, ‖(highFreq n)ᶜ.indicator s ξ‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
      intro n
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        (hsm.indicator (measurableSet_highFreq n).compl)]
      norm_num
    simp_rw [e]
    have hc := (ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto 0
    rw [ENNReal.zero_rpow_of_pos (by norm_num)] at hc
    exact hc.comp hlim
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp_rw [hnorm]
  have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hL
  rw [ENNReal.toReal_zero] at h
  exact h

/-- For an integrable symbol `v`, `physField` of `v` cut to `highFreq n` converges to `physField v`
at every point. -/
theorem physField_cut_tendsto {v : Space → Coef} (hv : Integrable v volume) (y : Space) :
    Tendsto (fun n => physField ((highFreq n).indicator v) y) atTop (𝓝 (physField v y)) := by
  have h : Tendsto (fun n => 𝓕⁻ ((highFreq n).indicator v) y) atTop (𝓝 (𝓕⁻ v y)) := by
    simp only [Real.fourierInv_eq']
    refine tendsto_integral_of_dominated_convergence (fun ξ => ‖v ξ‖) ?_ hv.norm ?_ ?_
    · intro n
      exact (Continuous.aestronglyMeasurable (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_const.mul
          (continuous_id.inner continuous_const))).mul continuous_const))).smul
        (hv.aestronglyMeasurable.indicator (measurableSet_highFreq n))
    · intro n
      refine Eventually.of_forall fun ξ => ?_
      rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
      exact norm_indicator_le_norm_self _ _
    · filter_upwards [Measure.ae_ne volume 0] with ξ hξ
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_mem_highFreq hξ] with n hn
      rw [Set.indicator_of_mem hn]
  exact (realVec.continuous.tendsto _).comp h

/-- For a smooth `x` in `X` (`IsSmoothX x`), the velocity of `x` equals `physField (velSymbol x)`
almost everywhere, if `HomWiener` holds. The proof cuts off the frequencies below `1/(n + 1)`: the
cut elements `yₙ` of `X` tend to `x` (`Internal.VelocityOfSymbol.tendsto_cut`), so their velocities
tend to `velocity x` in `L⁶`, and they equal `physField` of the cut symbol, which tends to
`physField (velSymbol x)` at every point (`physField_cut_tendsto`). The two limits agree almost
everywhere, because the `L⁶` norm of a limit almost everywhere is at most the lower limit of the
norms. -/
theorem velocity_ae_physField (hW : HomWiener) (x : X) (hx : IsSmoothX x) :
    (velocity x : Space → Space) =ᵐ[volume] physField (velSymbol x) := by
  set v := velSymbol x with hvdef
  have hvi : Integrable v volume := integrable_velSymbol hW hx
  have hva : v =ᵐ[volume] fun ξ => ((2 * π * ‖ξ‖)⁻¹ : ℝ) • symX x ξ := velSymbol_ae x
  have hy : ∀ n, ∃ z : X, ((z : L2C) : Space → Coef) =ᵐ[volume]
      fun ξ => (highFreq n).indicator (fun _ => (1 : ℝ)) ξ • (x : L2C) ξ := fun n =>
    Freq.exists_mul x _ (measurable_const.indicator (measurableSet_highFreq n)) 1
      (fun ξ => by
        by_cases h : ξ ∈ highFreq n
        · simp only [Set.indicator_of_mem h, abs_one, le_refl]
        · simp only [Set.indicator_of_notMem h, abs_zero, zero_le_one])
      (fun ξ => indicator_neg_highFreq n _ (fun _ => rfl) ξ)
  have hg : ∀ n, ∃ z : X, ((z : L2C) : Space → Coef) =ᵐ[volume]
      fun ξ => (highFreq n).indicator (fun ζ : Space => ((2 * π * ‖ζ‖)⁻¹ : ℝ)) ξ • (x : L2C) ξ :=
    fun n => Freq.exists_mul x _
      ((by fun_prop : Measurable fun ζ : Space => ((2 * π * ‖ζ‖)⁻¹ : ℝ)).indicator
        (measurableSet_highFreq n)) ((n : ℝ) + 1) (abs_indicator_inv_le n)
      (fun ξ => indicator_neg_highFreq n _ (fun ζ => by simp only [norm_neg]) ξ)
  choose y hy using hy
  choose g hg using hg
  have hhalf : ∀ n, IsHalfSspOf (g n) (y n) := by
    intro n
    unfold IsHalfSspOf
    filter_upwards [hy n, hg n] with ξ e1 e2
    rw [e1, e2, smul_smul]
    congr 1
    by_cases h : ξ ∈ highFreq n
    · simp only [Set.indicator_of_mem h]
      have hp := pos_of_mem_highFreq h
      rw [mul_inv_cancel₀ (mul_pos (by positivity) hp).ne']
    · simp only [Set.indicator_of_notMem h, mul_zero]
  have hgv : ∀ n, ((g n : L2C) : Space → Coef) =ᵐ[volume] (highFreq n).indicator v := by
    intro n
    filter_upwards [hg n, hva] with ξ e1 e2
    rw [e1]
    by_cases h : ξ ∈ highFreq n
    · simp only [Set.indicator_of_mem h]
      rw [e2]
      rfl
    · simp only [Set.indicator_of_notMem h, zero_smul]
  have hvel : ∀ n, ((velocity (y n) : L6R) : Space → Space) =ᵐ[volume]
      physField ((highFreq n).indicator v) := by
    intro n
    have h1 : MemLp ((highFreq n).indicator v) 1 volume :=
      memLp_one_iff_integrable.2 (hvi.indicator (measurableSet_highFreq n))
    have h2 : MemLp ((highFreq n).indicator v) 2 volume := (Lp.memLp (g n : L2C)).ae_eq (hgv n)
    have e : (g n : L2C) = toLpOrZero 2 ((highFreq n).indicator v) := by
      apply Lp.ext
      rw [toLpOrZero, dite_eq_left h2]
      exact (hgv n).trans h2.coeFn_toLp.symm
    have e' : toPhys (g n : L2C) = realPart (freqTrL2.symm (g n : L2C)) := rfl
    have h3 : ((freqTrL2.symm (g n : L2C) : L2C) : Space → Coef) =ᵐ[volume]
        𝓕⁻ ((highFreq n).indicator v) := by
      rw [e]
      exact freqTrL1L2.2 _ h1 h2
    have h4 : ((realPart (freqTrL2.symm (g n : L2C)) : L2R) : Space → Space) =ᵐ[volume]
        fun a => realVec ((freqTrL2.symm (g n : L2C) : L2C) a) :=
      ContinuousLinearMap.coeFn_compLpL (p := 2) (μ := volume) realVec (freqTrL2.symm (g n : L2C))
    filter_upwards [velocityInverts_holds (g n) (y n) (hhalf n), h4, h3] with ξ e1 e2 e3
    rw [e1, e', e2, e3]
    rfl
  have hconv : Tendsto y atTop (𝓝 x) := tendsto_cut x y hy
  set F : Space → Space := ((velocity x : L6R) : Space → Space) with hF
  have hdiff : ∀ n, (fun ξ => F ξ - physField ((highFreq n).indicator v) ξ) =ᵐ[volume]
      ((velocity (x - y n) : L6R) : Space → Space) := by
    intro n
    rw [map_sub]
    filter_upwards [Lp.coeFn_sub (velocity x) (velocity (y n)), hvel n] with ξ e1 e2
    rw [e1, Pi.sub_apply, e2]
  have hmeas : ∀ n, AEStronglyMeasurable
      (fun ξ => F ξ - physField ((highFreq n).indicator v) ξ) volume :=
    fun n => (Lp.aestronglyMeasurable _).congr (hdiff n).symm
  have hlim : ∀ᵐ ξ ∂volume, Tendsto (fun n => F ξ - physField ((highFreq n).indicator v) ξ) atTop
      (𝓝 (F ξ - physField v ξ)) :=
    Eventually.of_forall fun ξ => tendsto_const_nhds.sub (physField_cut_tendsto hvi ξ)
  have hnorm : Tendsto (fun n => eLpNorm (fun ξ => F ξ - physField ((highFreq n).indicator v) ξ)
      6 volume) atTop (𝓝 0) := by
    have e : ∀ n, eLpNorm (fun ξ => F ξ - physField ((highFreq n).indicator v) ξ) 6 volume =
        ENNReal.ofReal ‖velocity (x - y n)‖ := by
      intro n
      rw [eLpNorm_congr_ae (hdiff n), Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
    simp_rw [e]
    have hc : Tendsto (fun n => ‖velocity (x - y n)‖) atTop (𝓝 0) := by
      have h0 : Tendsto (fun n => x - y n) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := x)).sub hconv
      simpa using ((velocity.continuous.tendsto 0).comp h0).norm
    simpa using ENNReal.tendsto_ofReal hc
  have hle := Lp.eLpNorm_lim_le_liminf_eLpNorm (p := 6) hmeas _
    (aestronglyMeasurable_of_tendsto_ae atTop hmeas hlim) hlim
  have hz : eLpNorm (fun ξ => F ξ - physField v ξ) 6 volume = 0 :=
    le_antisymm (le_of_le_of_eq hle hnorm.liminf_eq) (zero_le)
  rw [eLpNorm_eq_zero_iff (by norm_num)] at hz
  filter_upwards [hz] with ξ hξ
  exact sub_eq_zero.1 hξ

end Internal.VelocityOfSymbol

/-- If `HomWiener` holds, the velocity of a smooth element `x` of `X` is `physField (velSymbol x)`
almost everywhere. This is `HomWiener → VelocityOfSymbol`, where smooth means `IsSmoothX x`, all
homogeneous Sobolev norms finite, and `physField` is the real part of the inverse Fourier transform.
The proof is `Breakdown.FarField.Internal.VelocityOfSymbol.velocity_ae_physField` applied to
`HomWiener`, to `x` and to its smoothness. -/
theorem velocityOfSymbolOfWiener_holds : VelocityOfSymbolOfWiener := fun hW x hx =>
  Internal.VelocityOfSymbol.velocity_ae_physField hW x hx

end Breakdown.FarField
