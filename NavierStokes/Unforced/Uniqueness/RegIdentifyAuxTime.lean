/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Uniqueness.RegToolkit
public import PDE.Analysis.Complex.Definitions
public import PDE.Analysis.ENNReal.Basic

/-!
# Continuity in time and joint measurability of the nonlinear term

Along a curve `F` of symbols that is continuous in every `Hᵐ` on `[0, T]` and solenoidal at each
time, the nonlinear term `N(F(s))(ξ)` is continuous in `s` at each frequency `ξ` and jointly
measurable in `(s, ξ)`. These are `Breakdown.SmoothFlow.continuousOn_nonlinSymbol_apply` and
`Breakdown.SmoothFlow.aestronglyMeasurable_uncurry_nonlinSymbol`, the second up to a null set.
`NavierStokes.Unforced.Uniqueness.RegIdentifyAux` and
`NavierStokes.Unforced.Frac.RegPowerBilinIntegral` use both to integrate the nonlinear term in time
at each frequency.

## Motivation

The mild equation integrates the nonlinear term in time at each frequency, and the exchange with
the integral over the frequencies needs joint measurability. This module proves both properties
along a solution on the Fourier side. It serves the identification of the Fourier solution with
the mild solution, in the regularity step of the chain from a profile to the breakdown on `ℝ³`
(question `unforced`).

## The idea

The convolution of two square integrable functions is bounded at each point by the product of
their `L²` norms. The difference of two convolutions is
`(u - u₀) ∗ (v - v₀) + (u - u₀) ∗ v₀ + u₀ ∗ (v - v₀)`, so a convolution is continuous in a
parameter when both factors move continuously in `L²`. Along a curve that is continuous in `H¹`
the components of `F(s)` and of `η F(s)` do so. Hence the nonlinear term at a fixed frequency
is continuous in time. It is measurable in `ξ`, and a function that is continuous in time and
measurable in `ξ` is jointly measurable.

## Main results

* **all** `Breakdown.SmoothFlow.continuousOn_nonlinSymbol_apply`: for a curve `F` that is
  continuous in every `Hᵐ` on `[0, T]` and solenoidal at each time, and every `ξ`, the function
  `s ↦ N(F(s))(ξ)` is continuous on `[0, T]`.
* **all** `Breakdown.SmoothFlow.aestronglyMeasurable_uncurry_nonlinSymbol`: for such a curve,
  `(s, ξ) ↦ N(F(s))(ξ)` is measurable up to a null set for the product of Lebesgue measure on
  `[0, T]` and on `ℝ³`.
* **general lemma** `Breakdown.SmoothFlow.Internal.convC_sub_eq`: the formula above for the
  difference of two convolutions of square integrable functions.
* **general lemma** `Breakdown.SmoothFlow.Internal.tendsto_convC`: if `u(s)` tends to `u(t)` and
  `v(s)` to `v(t)` in `L²`, then `(u(s) ∗ v(s))(ξ)` tends to `(u(t) ∗ v(t))(ξ)`.
* **general lemma** `Breakdown.SmoothFlow.Internal.stronglyMeasurable_nonlinSymbol`: for a symbol
  `f` that is measurable up to a null set, `N(f)` is measurable.
* And 12 further lemmas on components, measurability and limits.

## Relations

Uses the definitions of `NavierStokes.Unforced.Uniqueness.RegToolkit`. The two theorems are used
by `NavierStokes.Unforced.Uniqueness.RegIdentifyAux` and
`NavierStokes.Unforced.Frac.RegPowerBilinIntegral`;
`NavierStokes.Unforced.CertTorus.BilinSymbol` and
`NavierStokes.Unforced.CertTorus.DuhamelSymbolOfBilinSymbol` import the module.

The module uses the shared lemmas `Breakdown.SmoothFlow.enorm_convC_le` of
`NavierStokes.Unforced.Uniqueness.RegDefs`.

## What stays open

Nothing: the lemmas are proved in full generality as stated.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal FourierTransform Topology
open MeasureTheory Set Real Filter

noncomputable section

namespace Breakdown.SmoothFlow

open Breakdown.Freq

namespace Internal

/-- For square integrable `u`, `v`, `u₀`, `v₀`, `convC u v ξ - convC u₀ v₀ ξ = convC (u - u₀) (v -
v₀) ξ + convC (u - u₀) v₀ ξ + convC u₀ (v - v₀) ξ`. Here `convC` is the convolution of two complex
functions on `ℝ³`. -/
lemma convC_sub_eq {u v u₀ v₀ : Space → ℂ} (hu : MemLp u 2 volume) (hv : MemLp v 2 volume)
    (hu₀ : MemLp u₀ 2 volume) (hv₀ : MemLp v₀ 2 volume) (ξ : Space) :
    convC u v ξ - convC u₀ v₀ ξ =
      convC (u - u₀) (v - v₀) ξ + convC (u - u₀) v₀ ξ + convC u₀ (v - v₀) ξ := by
  have hsub := Measure.measurePreserving_sub_left (volume : Measure Space) ξ
  have hi : ∀ {a b : Space → ℂ}, MemLp a 2 volume → MemLp b 2 volume →
      Integrable (fun η => a η * b (ξ - η)) volume :=
    fun ha hb => ha.integrable_mul (hb.comp_measurePreserving hsub)
  have h3 : Integrable (fun η => (u - u₀) η * (v - v₀) (ξ - η) + (u - u₀) η * v₀ (ξ - η))
      volume := (hi (hu.sub hu₀) (hv.sub hv₀)).add (hi (hu.sub hu₀) hv₀)
  simp only [convC]
  rw [← integral_sub (hi hu hv) (hi hu₀ hv₀),
    ← integral_add (hi (hu.sub hu₀) (hv.sub hv₀)) (hi (hu.sub hu₀) hv₀),
    ← integral_add h3 (hi hu₀ (hv.sub hv₀))]
  congr 1
  funext η
  simp only [Pi.sub_apply]
  ring

/-- If `u(s) → u(t)` and `v(s) → v(t)` in `L²` as `s → t` within a set `S`, then
`(u(s) ∗ v(s))(ξ) → (u(t) ∗ v(t))(ξ)` for every `ξ`. Here `t` is in `S`, and `u(s)`, `v(s)` are
square integrable for `s` in `S`. -/
lemma tendsto_convC {S : Set ℝ} {t : ℝ} {u v : ℝ → Space → ℂ}
    (hm : ∀ s ∈ S, MemLp (u s) 2 volume ∧ MemLp (v s) 2 volume) (ht : t ∈ S)
    (hu : Tendsto (fun s => ∫⁻ η, ‖(u s - u t) η‖ₑ ^ 2) (𝓝[S] t) (𝓝 0))
    (hv : Tendsto (fun s => ∫⁻ η, ‖(v s - v t) η‖ₑ ^ 2) (𝓝[S] t) (𝓝 0)) (ξ : Space) :
    Tendsto (fun s => convC (u s) (v s) ξ) (𝓝[S] t) (𝓝 (convC (u t) (v t) ξ)) := by
  rw [tendsto_iff_edist_tendsto_0]
  set X : ℝ → ℝ≥0∞ := fun s => (∫⁻ η, ‖(u s - u t) η‖ₑ ^ 2) ^ (1 / (2 : ℝ))
  set Y : ℝ → ℝ≥0∞ := fun s => (∫⁻ η, ‖(v s - v t) η‖ₑ ^ 2) ^ (1 / (2 : ℝ))
  set A : ℝ≥0∞ := (∫⁻ η, ‖u t η‖ₑ ^ 2) ^ (1 / (2 : ℝ))
  set B : ℝ≥0∞ := (∫⁻ η, ‖v t η‖ₑ ^ 2) ^ (1 / (2 : ℝ))
  have hfin : ∀ {w : Space → ℂ}, MemLp w 2 volume → (∫⁻ η, ‖w η‖ₑ ^ 2) ^ (1 / (2 : ℝ)) ≠ ⊤ := by
    intro w hw
    have h2 := (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top two_ne_zero
      ENNReal.ofNat_ne_top hw.aestronglyMeasurable).1 hw.eLpNorm_lt_top
    simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two] at h2
    exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) h2.ne
  have hA : A ≠ ⊤ := hfin (hm t ht).1
  have hB : B ≠ ⊤ := hfin (hm t ht).2
  have hX : Tendsto X (𝓝[S] t) (𝓝 0) := tendsto_rpow_half_zero hu
  have hY : Tendsto Y (𝓝[S] t) (𝓝 0) := tendsto_rpow_half_zero hv
  have hG : Tendsto (fun s => X s * Y s + X s * B + A * Y s) (𝓝[S] t) (𝓝 0) := by
    have h1 : Tendsto (fun s => X s * Y s) (𝓝[S] t) (𝓝 (0 * 0)) :=
      ENNReal.Tendsto.mul hX (Or.inr ENNReal.zero_ne_top) hY (Or.inr ENNReal.zero_ne_top)
    have h2 : Tendsto (fun s => X s * B) (𝓝[S] t) (𝓝 (0 * B)) :=
      ENNReal.Tendsto.mul_const hX (Or.inr hB)
    have h3 : Tendsto (fun s => A * Y s) (𝓝[S] t) (𝓝 (A * 0)) :=
      ENNReal.Tendsto.const_mul hY (Or.inr hA)
    simpa using (h1.add h2).add h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hG
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  obtain ⟨hus, hvs⟩ := hm s hs
  obtain ⟨hut, hvt⟩ := hm t ht
  rw [eDist_eq_eNorm_sub, convC_sub_eq hus hvs hut hvt]
  calc ‖convC (u s - u t) (v s - v t) ξ + convC (u s - u t) (v t) ξ + convC (u t) (v s - v t) ξ‖ₑ
      ≤ ‖convC (u s - u t) (v s - v t) ξ‖ₑ + ‖convC (u s - u t) (v t) ξ‖ₑ +
          ‖convC (u t) (v s - v t) ξ‖ₑ := by
        refine (eNorm_add_le _ _).trans ?_
        gcongr
        exact eNorm_add_le _ _
    _ ≤ X s * Y s + X s * B + A * Y s := by
        gcongr
        · exact enorm_convC_le _ _ (hus.sub hut).aestronglyMeasurable (hvs.sub hvt).aestronglyMeasurable ξ
        · exact enorm_convC_le _ _ (hus.sub hut).aestronglyMeasurable hvt.aestronglyMeasurable ξ
        · exact enorm_convC_le _ _ hut.aestronglyMeasurable (hvs.sub hvt).aestronglyMeasurable ξ

lemma coord_sq_le (c : ℂ) (f : Space → Coef) (η : Space) (i j : Fin 3) :
    ‖c * ((η j : ℝ) : ℂ) * f η i‖ₑ ^ 2 ≤
      ‖c‖ₑ ^ 2 * (ENNReal.ofReal (hsWeight 1 η) * ‖f η‖ₑ ^ 2) := by
  rw [show c * ((η j : ℝ) : ℂ) * f η i = c * (((η j : ℝ) : ℂ) * f η i) by ring, eNorm_mul,
    mul_pow]
  gcongr
  rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (by unfold hsWeight; positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [norm_mul, Complex.norm_real, mul_pow]
  have h1 : ‖f η i‖ ^ 2 ≤ ‖f η‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le (f η) i) 2
  have h1' : ‖η j‖ ^ 2 ≤ ‖η‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le η j) 2
  have h3 : ‖η j‖ ^ 2 * ‖f η i‖ ^ 2 ≤ ‖η‖ ^ 2 * ‖f η‖ ^ 2 :=
    mul_le_mul h1' h1 (by positivity) (by positivity)
  unfold hsWeight
  nlinarith [sq_nonneg ‖f η‖]

lemma lintegral_component_le (f : Space → Coef) (i : Fin 3) :
    ∫⁻ η, ‖f η i‖ₑ ^ 2 ≤ hsNormSq 1 f :=
  lintegral_mono fun η => Breakdown.SmoothFlow.component_sq_le_weight f η i

lemma lintegral_coord_le (c : ℂ) (f : Space → Coef) (i j : Fin 3) :
    ∫⁻ η, ‖c * ((η j : ℝ) : ℂ) * f η i‖ₑ ^ 2 ≤ ‖c‖ₑ ^ 2 * hsNormSq 1 f := by
  rw [hsNormSq, ← lintegral_const_mul' _ _ (by simp)]
  exact lintegral_mono fun η => coord_sq_le c f η i j

lemma aestronglyMeasurable_coord {f : Space → Coef} (hf : AEStronglyMeasurable f volume)
    (c : ℂ) (i j : Fin 3) : AEStronglyMeasurable (fun η => c * ((η j : ℝ) : ℂ) * f η i) volume :=
  (aestronglyMeasurable_const.mul
    (Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 _ j)).aestronglyMeasurable).mul
    (Freq.aesm_comp hf i)

lemma tendsto_convC_component {T : ℝ} {F : ℝ → Space → Coef} (hF : IsHsCurve 1 F 0 T)
    {t : ℝ} (ht : t ∈ Icc 0 T) (c : ℂ) (i j : Fin 3) (ξ : Space) :
    Tendsto (fun s => convC (fun η => F s η j) (fun η => c * ((η j : ℝ) : ℂ) * F s η i) ξ)
      (𝓝[Icc 0 T] t)
      (𝓝 (convC (fun η => F t η j) (fun η => c * ((η j : ℝ) : ℂ) * F t η i) ξ)) := by
  have hc : ‖c‖ₑ ^ 2 ≠ ⊤ := by simp
  refine tendsto_convC (u := fun s η => F s η j) (v := fun s η => c * ((η j : ℝ) : ℂ) * F s η i)
    (fun s hs => ⟨?_, ?_⟩) ht ?_ ?_ ξ
  · exact Breakdown.SmoothFlow.memLp_two_of_lintegral_sq (Freq.aesm_comp (hF.1 s hs).1 j)
      ((lintegral_component_le _ j).trans_lt (hF.1 s hs).2)
  · exact Breakdown.SmoothFlow.memLp_two_of_lintegral_sq (aestronglyMeasurable_coord (hF.1 s hs).1 c i j)
      ((lintegral_coord_le c _ i j).trans_lt (ENNReal.mul_lt_top hc.lt_top (hF.1 s hs).2))
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hF.2 t ht)
      (fun _ => bot_le) (fun s => ?_)
    have heq : ∀ η, ((fun η => F s η j) - fun η => F t η j) η = (F s - F t) η j := fun η => by
      simp
    simp only [heq]
    exact lintegral_component_le _ j
  · have h0 : Tendsto (fun s => ‖c‖ₑ ^ 2 * hsNormSq 1 (F s - F t)) (𝓝[Icc 0 T] t) (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul (hF.2 t ht) (Or.inr hc)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
      (fun _ => bot_le) (fun s => ?_)
    have heq : ∀ η, ((fun η => c * ((η j : ℝ) : ℂ) * F s η i) -
        fun η => c * ((η j : ℝ) : ℂ) * F t η i) η = c * ((η j : ℝ) : ℂ) * (F s - F t) η i :=
      fun η => by simp [mul_sub]
    simp only [heq]
    exact lintegral_coord_le c _ i j

lemma stronglyMeasurable_convC {u v : Space → ℂ} (hu : StronglyMeasurable u)
    (hv : StronglyMeasurable v) : StronglyMeasurable (convC u v) := by
  unfold convC
  exact StronglyMeasurable.integral_prod_right (f := fun ξ η => u η * v (ξ - η))
    ((hu.comp_measurable measurable_snd).mul (hv.comp_measurable (measurable_fst.sub measurable_snd)))

/-- For a symbol `f` that is measurable up to a null set, `nonlinSymbol f` is strongly measurable.
-/
lemma stronglyMeasurable_nonlinSymbol {f : Space → Coef} (hf : AEStronglyMeasurable f volume) :
    StronglyMeasurable (nonlinSymbol f) := by
  set f' := hf.mk f
  have hf' : StronglyMeasurable f' := hf.stronglyMeasurable_mk
  have h1 : ∀ j : Fin 3, (fun η => f η j) =ᵐ[volume] fun η => f' η j := fun j =>
    hf.ae_eq_mk.mono fun η h => congrArg (fun z : Coef => z j) h
  have h2 : ∀ i j : Fin 3, (fun η => 2 * (π : ℂ) * Complex.I * ((η j : ℝ) : ℂ) * f η i) =ᵐ[volume]
      fun η => 2 * (π : ℂ) * Complex.I * ((η j : ℝ) : ℂ) * f' η i := fun i j =>
    hf.ae_eq_mk.mono fun η h =>
      congrArg (fun z : Coef => 2 * (π : ℂ) * Complex.I * ((η j : ℝ) : ℂ) * z i) h
  have hA : advectionSymbol f = advectionSymbol f' := by
    funext ξ
    simp only [advectionSymbol, advectionBilin]
    congr 1
    funext i
    exact Finset.sum_congr rfl fun j _ => convC_congr_ae (h1 j) (h2 i j) ξ
  have hcm : ∀ i : Fin 3, Measurable fun η => f' η i := fun i =>
    (PiLp.continuous_apply 2 _ i).measurable.comp hf'.measurable
  have hAm : Measurable (advectionSymbol f') := by
    unfold advectionSymbol advectionBilin
    refine (PiLp.continuous_toLp 2 _).measurable.comp (Measurable.of_eval fun i => ?_)
    refine Finset.measurable_sum _ fun j _ => (stronglyMeasurable_convC ?_ ?_).measurable
    · exact (hcm j).stronglyMeasurable
    · exact ((measurable_const.mul (Complex.measurable_ofReal.comp
        (PiLp.continuous_apply 2 _ j).measurable)).mul (hcm i)).stronglyMeasurable
  have hAi : ∀ i : Fin 3, Measurable fun ξ => advectionSymbol f' ξ i := fun i =>
    (PiLp.continuous_apply 2 _ i).measurable.comp hAm
  have hxi : ∀ i : Fin 3, Measurable fun ξ : Space => ((ξ i : ℝ) : ℂ) := fun i =>
    Complex.measurable_ofReal.comp (PiLp.continuous_apply 2 _ i).measurable
  have hn : Measurable fun ξ : Space => (((‖ξ‖ ^ 2)⁻¹ : ℝ) : ℂ) :=
    Complex.measurable_ofReal.comp (by fun_prop)
  have hfv : Measurable freqVec := complexifyVec.continuous.measurable
  unfold nonlinSymbol
  rw [hA]
  refine Measurable.stronglyMeasurable ?_
  unfold divFreeC
  exact (hAm.sub ((hn.mul (Finset.measurable_sum _ fun i _ => (hxi i).mul (hAi i))).smul hfv)).neg

end Internal

open Internal

/-- Along a curve `F` continuous in every `Hᵐ` on `[0, T]` and solenoidal at each time,
`s ↦ nonlinSymbol (F s) ξ` is continuous on `[0, T]` for every `ξ`. -/
theorem continuousOn_nonlinSymbol_apply {T : ℝ} {F : ℝ → Space → Coef}
    (hF : ∀ m, IsHsCurve m F 0 T) (_hs : ∀ t ∈ Icc 0 T, IsSolenoidalSymbol (F t)) (ξ : Space) :
    ContinuousOn (fun s => nonlinSymbol (F s) ξ) (Icc 0 T) := by
  intro t ht
  unfold nonlinSymbol
  refine ((continuous_divFreeC ξ).tendsto _).comp ?_ |>.neg
  unfold advectionSymbol advectionBilin
  refine (PiLp.continuous_toLp 2 _).tendsto _ |>.comp (tendsto_pi_nhds.2 fun i => ?_)
  exact tendsto_finsetSum _ fun j _ =>
    tendsto_convC_component (hF 1) ht (2 * (π : ℂ) * Complex.I) i j ξ

/-- For a curve `F` that is continuous in every `Hᵐ` on `[0, T]` and solenoidal at each time,
`(s, ξ) ↦ nonlinSymbol (F s) ξ` is measurable up to a null set. The measure is the product of
Lebesgue measure on `[0, T]` and on `ℝ³`. -/
theorem aestronglyMeasurable_uncurry_nonlinSymbol {T : ℝ} {F : ℝ → Space → Coef}
    (hF : ∀ m, IsHsCurve m F 0 T) (hs : ∀ t ∈ Icc 0 T, IsSolenoidalSymbol (F t)) :
    AEStronglyMeasurable (Function.uncurry fun s ξ => nonlinSymbol (F s) ξ)
      ((volume.restrict (Icc 0 T)).prod volume) := by
  by_cases hT : 0 ≤ T
  swap
  · rw [Icc_eq_empty (by linarith), Measure.restrict_empty, Measure.zero_prod]
    exact aestronglyMeasurable_zero_measure _
  set G : ℝ → Space → Coef := fun s => nonlinSymbol (F (projIcc 0 T hT s))
  have hGc : ∀ ξ, Continuous fun s => G s ξ := fun ξ =>
    (continuousOn_nonlinSymbol_apply hF hs ξ).comp_continuous
      (continuous_subtype_val.comp continuous_projIcc) (fun s => (projIcc 0 T hT s).2)
  have hGm : ∀ s, StronglyMeasurable (G s) := fun s =>
    stronglyMeasurable_nonlinSymbol ((hF 0).1 _ (projIcc 0 T hT s).2).1
  have hJ := stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable hGc hGm
  have hae : ∀ᵐ p ∂((volume.restrict (Icc 0 T)).prod (volume : Measure Space)), p.1 ∈ Icc 0 T := by
    rw [ae_iff]
    have hset : {p : ℝ × Space | ¬ p.1 ∈ Icc 0 T} = (Icc 0 T)ᶜ ×ˢ univ := by
      ext p
      simp
    rw [hset, Measure.prod_prod, Measure.restrict_apply measurableSet_Icc.compl, compl_inter_self,
      measure_empty, zero_mul]
  refine hJ.aestronglyMeasurable.congr ?_
  filter_upwards [hae] with p hp
  simp only [Function.uncurry, G, projIcc_of_mem hT hp]

end Breakdown.SmoothFlow
