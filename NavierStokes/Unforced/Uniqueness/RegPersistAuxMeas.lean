/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Uniqueness.RegPersistAuxDefs
public import PDE.Analysis.Complex.Definitions
public import PDE.Analysis.ENNReal.Basic

/-!
# Joint measurability of the size of the nonlinear term along a solution

To exchange the integral in time of the Duhamel formula with the integral over the frequencies, the
size of the nonlinear term must be jointly measurable.
`Breakdown.SmoothFlow.aemeasurable_enorm_nonlinSymbol` proves it: for a curve `F` that is continuous
in `H³` on `[a, b]` and solenoidal at each time, `(t, ξ) ↦ |N(F(t))(ξ)|` is measurable up to a null
set on `[a, b] × ℝ³`. `NavierStokes.Unforced.Uniqueness.RegPersistAuxGain` and
`NavierStokes.Unforced.Uniqueness.RegAprioriAuxEnergy` use it, and so do two modules of the folder
`Frac`.

## Motivation

The estimates of the Duhamel integral exchange the integral in time with the integral over the
frequencies. This needs the measurability of `(t, ξ) ↦ |N(F(t))(ξ)|`, which this module proves. It
serves the regularity step of the chain from a profile to the breakdown on `ℝ³`
(question `unforced`).

## The idea

The nonlinear term is `-P(ξ)` applied to a sum of convolutions of components of `F(t)` with
components of `η F(t)`. For a symbol in `H³` these factors are square integrable, and along a
curve that is continuous in `H³` they move continuously in `L²`. So each convolution, and with
it the nonlinear term at a fixed frequency, is continuous in time. It is measurable in `ξ`. A
function that is continuous in time and measurable in `ξ` is jointly measurable.

## Main results

* **all** `Breakdown.SmoothFlow.aemeasurable_enorm_nonlinSymbol`: for a curve `F` that is
  continuous in `H³` on `[a, b]` and solenoidal at each time, the function
  `(t, ξ) ↦ |N(F(t))(ξ)|` is measurable up to a null set for the product of Lebesgue measure on
  `[a, b]` and on `ℝ³`.

The other 19 declarations of the module are private.

## Relations

Uses the definitions through `NavierStokes.Unforced.Uniqueness.RegPersistAuxDefs`. Used by
`NavierStokes.Unforced.Uniqueness.RegPersistAuxGain`,
`NavierStokes.Unforced.Uniqueness.RegAprioriAuxEnergy`,
`NavierStokes.Unforced.Frac.RegPowerDissipation` and `NavierStokes.Unforced.Frac.RegPowerMildGain`.

## What stays open

Nothing: the lemma is proved in full generality as stated.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal FourierTransform Topology InnerProductSpace
open MeasureTheory Set Real Filter

noncomputable section

namespace Breakdown.SmoothFlow

open Breakdown.Freq

open scoped Classical in
private def toL2C (g : Space → ℂ) : Lp ℂ 2 (volume : Measure Space) :=
  if h : MemLp g 2 volume then h.toLp g else 0

private theorem toL2C_eq {g : Space → ℂ} (h : MemLp g 2 volume) : toL2C g = h.toLp g := by
  unfold toL2C
  rw [dite_eq_left h]

private theorem tendsto_toL2C {S : Set ℝ} {s₀ : ℝ} (hs₀ : s₀ ∈ S) {p : ℝ → Space → ℂ}
    (hp : ∀ s ∈ S, MemLp (p s) 2 volume)
    (hpt : Tendsto (fun s => ∫⁻ η, ‖p s η - p s₀ η‖ₑ ^ 2) (𝓝[S] s₀) (𝓝 0)) :
    Tendsto (fun s => toL2C (p s)) (𝓝[S] s₀) (𝓝 (toL2C (p s₀))) := by
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  have e : ∀ᶠ s in 𝓝[S] s₀, (∫⁻ η, ‖p s η - p s₀ η‖ₑ ^ 2) ^ (1 / 2 : ℝ) =
      eLpNorm (⇑(toL2C (p s)) - ⇑(toL2C (p s₀))) 2 volume := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [toL2C_eq (hp s hs), toL2C_eq (hp s₀ hs₀),
      eLpNorm_congr_ae (((hp s hs).coeFn_toLp).sub ((hp s₀ hs₀).coeFn_toLp)), eLpNorm_two_eq ((hp s hs).aestronglyMeasurable.sub (hp s₀ hs₀).aestronglyMeasurable)]
    rfl
  refine Tendsto.congr' e ?_
  have h0 : (0 : ℝ≥0∞) = 0 ^ (1 / 2 : ℝ) := by rw [ENNReal.zero_rpow_of_pos (by norm_num)]
  rw [h0]
  exact ((ENNReal.continuous_rpow_const).tendsto 0).comp hpt

private theorem tendsto_integral_mul {S : Set ℝ} {s₀ : ℝ} (hs₀ : s₀ ∈ S) {p q : ℝ → Space → ℂ}
    (hp : ∀ s ∈ S, MemLp (p s) 2 volume) (hq : ∀ s ∈ S, MemLp (q s) 2 volume)
    (hpt : Tendsto (fun s => ∫⁻ η, ‖p s η - p s₀ η‖ₑ ^ 2) (𝓝[S] s₀) (𝓝 0))
    (hqt : Tendsto (fun s => ∫⁻ η, ‖q s η - q s₀ η‖ₑ ^ 2) (𝓝[S] s₀) (𝓝 0)) :
    Tendsto (fun s => ∫ η, p s η * q s η) (𝓝[S] s₀) (𝓝 (∫ η, p s₀ η * q s₀ η)) := by
  have hps : ∀ s ∈ S, MemLp (star (p s)) 2 volume := fun s hs => (hp s hs).star
  have hpst : Tendsto (fun s => ∫⁻ η, ‖star (p s) η - star (p s₀) η‖ₑ ^ 2) (𝓝[S] s₀) (𝓝 0) := by
    refine hpt.congr fun s => ?_
    congr 1
    funext η
    simp only [Pi.star_apply, ← star_sub]
    rw [← ofReal_norm, ← ofReal_norm, norm_star]
  have key : ∀ s ∈ S, ∫ η, p s η * q s η = ⟪toL2C (star (p s)), toL2C (q s)⟫_ℂ := by
    intro s hs
    rw [toL2C_eq (hps s hs), toL2C_eq (hq s hs), L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(hps s hs).coeFn_toLp, (hq s hs).coeFn_toLp] with η h1 h2
    rw [h1, h2]
    simp [mul_comm]
  have ht := Filter.Tendsto.inner (𝕜 := ℂ) (tendsto_toL2C hs₀ hps hpst) (tendsto_toL2C hs₀ hq hqt)
  rw [← key s₀ hs₀] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (key s hs).symm

private theorem one_le_hsWeight (k : ℕ) (η : Space) : 1 ≤ hsWeight k η :=
  one_le_pow₀ (le_add_of_nonneg_right (by positivity))

private theorem lintegral_coord_le (f : Space → Coef) (k : Fin 3) :
    ∫⁻ η, ‖f η k‖ₑ ^ 2 ≤ hsNormSq 3 f := by
  unfold hsNormSq
  refine lintegral_mono fun η => ?_
  rw [eNorm_sq_eq_ofReal_norm_sq, eNorm_sq_eq_ofReal_norm_sq, ← ENNReal.ofReal_mul (by unfold hsWeight; positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 := PiLp.norm_apply_le (f η) k
  have h2 := one_le_hsWeight 3 η
  calc ‖f η k‖ ^ 2 ≤ ‖f η‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ hsWeight 3 η * ‖f η‖ ^ 2 := le_mul_of_one_le_left (by positivity) h2

private theorem lintegral_grad_le (f : Space → Coef) (j i : Fin 3) :
    ∫⁻ η, ‖2 * (π : ℂ) * Complex.I * ((η j : ℝ) : ℂ) * f η i‖ₑ ^ 2 ≤
      ENNReal.ofReal (4 * π ^ 2) * hsNormSq 3 f := by
  unfold hsNormSq
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun η => ?_
  have hw0 : 0 ≤ hsWeight 3 η := by unfold hsWeight; positivity
  rw [eNorm_sq_eq_ofReal_norm_sq, eNorm_sq_eq_ofReal_norm_sq, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (mul_nonneg (by positivity) hw0)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 := PiLp.norm_apply_le (f η) i
  have h3 : |η j| ≤ ‖η‖ := by simpa using PiLp.norm_apply_le η j
  have hw : ‖η‖ ^ 2 ≤ hsWeight 3 η := by
    have := one_le_hsWeight 2 η
    unfold hsWeight at this ⊢
    calc ‖η‖ ^ 2 ≤ 1 + ‖η‖ ^ 2 := le_add_of_nonneg_left zero_le_one
      _ = (1 + ‖η‖ ^ 2) * 1 := by ring
      _ ≤ (1 + ‖η‖ ^ 2) * (1 + ‖η‖ ^ 2) ^ 2 := by gcongr
      _ = (1 + ‖η‖ ^ 2) ^ 3 := by ring
  have hnorm : ‖2 * (π : ℂ) * Complex.I * ((η j : ℝ) : ℂ) * f η i‖ = 2 * π * |η j| * ‖f η i‖ := by
    simp [abs_of_pos Real.pi_pos]
  have hj : |η j| ^ 2 ≤ hsWeight 3 η := (pow_le_pow_left₀ (abs_nonneg _) h3 2).trans hw
  calc ‖2 * (π : ℂ) * Complex.I * ((η j : ℝ) : ℂ) * f η i‖ ^ 2
      = 4 * π ^ 2 * |η j| ^ 2 * ‖f η i‖ ^ 2 := by rw [hnorm]; ring
    _ ≤ 4 * π ^ 2 * hsWeight 3 η * ‖f η‖ ^ 2 := by
      have hf2 : ‖f η i‖ ^ 2 ≤ ‖f η‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      have h4 := mul_le_mul_of_nonneg_left hj (by positivity : (0 : ℝ) ≤ 4 * π ^ 2)
      exact mul_le_mul h4 hf2 (sq_nonneg _) (mul_nonneg (by positivity) hw0)

private theorem continuousWithinAt_convC {F : ℝ → Space → Coef} {a b : ℝ}
    (h3 : IsHsCurve 3 F a b) (j i : Fin 3) (ξ : Space) {s₀ : ℝ} (hs₀ : s₀ ∈ Icc a b) :
    ContinuousWithinAt (fun s => convC (fun η => F s η j)
      (fun η => 2 * (π : ℂ) * Complex.I * ((η j : ℝ) : ℂ) * F s η i) ξ) (Icc a b) s₀ := by
  set gg : ℝ → Space → ℂ := fun s η => 2 * (π : ℂ) * Complex.I * ((η j : ℝ) : ℂ) * F s η i with hgg
  have hc : Continuous fun η : Space => 2 * (π : ℂ) * Complex.I * ((η j : ℝ) : ℂ) := by
    have := continuous_coord j
    fun_prop
  have hmC : ∀ s ∈ Icc a b, ∀ k : Fin 3, AEStronglyMeasurable (fun η => F s η k) volume :=
    fun s hs k => (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℂ) k).comp_aestronglyMeasurable (h3.1 s hs).1
  have hmemp : ∀ s ∈ Icc a b, MemLp (fun η => F s η j) 2 volume := fun s hs =>
    Breakdown.SmoothFlow.memLp_two_of_lintegral_sq (hmC s hs j) ((lintegral_coord_le _ j).trans_lt (h3.1 s hs).2)
  have hmemg : ∀ s ∈ Icc a b, MemLp (gg s) 2 volume := fun s hs =>
    Breakdown.SmoothFlow.memLp_two_of_lintegral_sq (hc.aestronglyMeasurable.mul (hmC s hs i))
      ((lintegral_grad_le _ j i).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (h3.1 s hs).2))
  have hmemq : ∀ s ∈ Icc a b, MemLp (fun η => gg s (ξ - η)) 2 volume := fun s hs =>
    (hmemg s hs).comp_measurePreserving (Measure.measurePreserving_sub_left volume ξ)
  have tp : Tendsto (fun s => ∫⁻ η, ‖F s η j - F s₀ η j‖ₑ ^ 2) (𝓝[Icc a b] s₀) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h3.2 s₀ hs₀)
      (fun _ => zero_le) fun s => ?_
    have e : (fun η => ‖F s η j - F s₀ η j‖ₑ ^ 2) = fun η => ‖(F s - F s₀) η j‖ₑ ^ 2 := by
      funext η
      simp
    rw [e]
    exact lintegral_coord_le _ j
  have tq : Tendsto (fun s => ∫⁻ η, ‖gg s (ξ - η) - gg s₀ (ξ - η)‖ₑ ^ 2) (𝓝[Icc a b] s₀) (𝓝 0) := by
    have hlim : Tendsto (fun s => ENNReal.ofReal (4 * π ^ 2) * hsNormSq 3 (F s - F s₀))
        (𝓝[Icc a b] s₀) (𝓝 0) := by
      have := ENNReal.Tendsto.const_mul (h3.2 s₀ hs₀) (Or.inr (ENNReal.ofReal_ne_top (r := 4 * π ^ 2)))
      rwa [mul_zero] at this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ => zero_le) fun s => ?_
    rw [lintegral_sub_left_eq_self (fun η => ‖gg s η - gg s₀ η‖ₑ ^ 2) ξ]
    have e : (fun η => ‖gg s η - gg s₀ η‖ₑ ^ 2) =
        fun η => ‖2 * (π : ℂ) * Complex.I * ((η j : ℝ) : ℂ) * (F s - F s₀) η i‖ₑ ^ 2 := by
      funext η
      simp [hgg, mul_sub]
    rw [e]
    exact lintegral_grad_le _ j i
  exact tendsto_integral_mul hs₀ hmemp hmemq tp tq

private theorem continuousOn_nonlinSymbol' {F : ℝ → Space → Coef} {a b : ℝ}
    (h3 : IsHsCurve 3 F a b) (ξ : Space) :
    ContinuousOn (fun s => nonlinSymbol (F s) ξ) (Icc a b) := by
  have hA : ContinuousOn (fun s => advectionSymbol (F s) ξ) (Icc a b) := by
    unfold advectionSymbol advectionBilin
    exact (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun i =>
      continuousOn_finsetSum _ fun j _ => fun s hs => continuousWithinAt_convC h3 j i ξ hs)
  have hL : Continuous (divFreeC ξ) := by
    unfold divFreeC
    have := PiLp.continuous_apply 2 (fun _ : Fin 3 => ℂ)
    fun_prop
  unfold nonlinSymbol
  exact (hL.comp_continuousOn hA).neg

/-- The size `|N(F(t))(ξ)|` of the nonlinear term is jointly measurable in `(t, ξ)`, up to a null
set. Here `F` is a curve that is continuous in `H³` on `[a, b]` and solenoidal at each time, and the
measure is the product of Lebesgue measure on `[a, b]` and on `ℝ³`. The proof clamps the time to
`[a, b]` with `projIcc`: the clamped function is continuous in time at each `ξ` by
`continuousOn_nonlinSymbol'` and measurable in `ξ` by `measurable_nonlinSymbol`, hence jointly
measurable, and it agrees with the original for almost every `(t, ξ)`. -/
theorem aemeasurable_enorm_nonlinSymbol {F : ℝ → Space → Coef} {a b : ℝ}
    (h3 : IsHsCurve 3 F a b) (_hs : ∀ t ∈ Icc a b, IsSolenoidalSymbol (F t)) :
    AEMeasurable (fun p : ℝ × Space => ‖nonlinSymbol (F p.1) p.2‖ₑ)
      ((volume.restrict (Icc a b)).prod volume) := by
  rcases lt_or_ge b a with hba | hab
  · have h0 : volume.restrict (Icc a b) = 0 := by
      rw [Icc_eq_empty (not_le.mpr hba), Measure.restrict_empty]
    rw [h0, Measure.zero_prod]
    exact aemeasurable_zero_measure
  set c : ℝ → ℝ := fun s => (projIcc a b hab s : ℝ) with hcdef
  have hc : Continuous c := continuous_subtype_val.comp continuous_projIcc
  have hcm : ∀ s, c s ∈ Icc a b := fun s => (projIcc a b hab s).2
  have hmeas : Measurable (Function.uncurry fun s ξ => ‖nonlinSymbol (F (c s)) ξ‖ₑ) := by
    refine measurable_uncurry_of_continuous_of_measurable (fun ξ => ?_) (fun s => ?_)
    · exact continuous_eNorm.comp ((continuousOn_nonlinSymbol' h3 ξ).comp_continuous hc hcm)
    · exact (measurable_nonlinSymbol (h3.1 (c s) (hcm s)).1).eNorm
  refine hmeas.aemeasurable.congr ?_
  have hae : ∀ᵐ p ∂((volume.restrict (Icc a b)).prod volume), p.1 ∈ Icc a b :=
    (Measure.quasiMeasurePreserving_fst (μ := volume.restrict (Icc a b)) (ν := (volume : Measure Space))).ae
      (p := fun s => s ∈ Icc a b) (ae_restrict_mem measurableSet_Icc)
  filter_upwards [hae] with p hp
  simp only [Function.uncurry, hcdef, projIcc_of_mem hab hp]

end Breakdown.SmoothFlow
