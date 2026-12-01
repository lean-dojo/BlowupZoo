/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCert.DecayPressureParts
public import NavierStokes.Unforced.FracCert.DecayPower
public import NavierStokes.Unforced.Uniqueness.RegPhysAuxPressurePart3
public import NavierStokes.Unforced.Uniqueness.RegPhysAuxProductPart2
import PDE.Analysis.Complex.Definitions

/-!
# The model pressure as a sum of Fourier multipliers applied to the products of the velocity

## Motivation

The decay of the model pressure `profilePressure U` is proved with the multiplier theorem.
That theorem needs the pressure in the form "multiplier applied to a function with known
decay". This module gives that form, the proposition `PressureRepresentationStatement`. It
serves the analogue with fractional dissipation of the step "a weak profile is a profile"
(question `unforced`).

## The idea

`V = profileField U` is the real inverse Fourier transform of an integrable symbol `f` with
`ξ·f(ξ) = 0`, `f(-ξ) = conj f(ξ)` and all weighted `L¹` moments. The transform of the
product `Vᵢ Vⱼ` is the convolution `Fᵢⱼ = fᵢ * fⱼ`, which again has all weighted `L¹`
moments. The symbol of the pressure is `-|ξ|⁻²` times the integral over `η` of
`(ξ·f(η)) (ξ·f(ξ-η))`, and expanding the two scalar products gives
`∑ᵢⱼ (-ξᵢ ξⱼ/|ξ|²) fᵢ(η) fⱼ(ξ-η)` under the integral. So the symbol equals
`∑ᵢⱼ pressureMultiplier i j · Fᵢⱼ` almost everywhere. The multiplier is bounded by one, so
each term keeps the moments.

## Main results

* **all** `Breakdown.FracCert.DecayPressureRep.pressureRepresentation_of`: the proposition
  `PressureRepresentationStatement`: for `1 < α < 5/4` and a weak rotating profile `U` with
  all moments and `ProfileDecay α U` there are functions `Fᵢⱼ` such that `Fᵢⱼ` is the
  transform of `Vᵢ Vⱼ` (`IsTransformOf`), the function `pressureMultiplier i j · Fᵢⱼ` has
  all moments in `L¹`, and `profilePressure U y` is the sum over `i, j` of the real parts of
  the inverse transforms of these functions at `y`. Hypothesis:
  `SymbolL1OfMomentsStatement`.

The module also has two private lemmas: the multiplier is measurable and bounded by one.

## Relations

The statement is defined in `NavierStokes.Unforced.FracCert.DecayPressureParts`. The proof
uses `Breakdown.FracCert.DecayPowerInternal.transform_of`, the convolution
`Breakdown.SmoothFlow.convC` and the pressure symbol of
`NavierStokes.Unforced.Uniqueness.RegPhysAuxPressurePart3`.
`NavierStokes.Unforced.FracCert.Main` closes the hypothesis
(`Breakdown.SteadyCert.ChainInternal.pressureRepresentation_holds`) and passes the result to
`Breakdown.FracCert.DecayPressureModel.modelPressureDecay_of`.

## What stays open

Nothing inside the module. The conditions `IsWeakRotatingProfile` and `ProfileDecay α U` of
the statement are not used in the proof; only the moments of `U` are.
-/

@[expose] public section

open MeasureTheory Set Real Filter
open scoped ENNReal ContDiff FourierTransform

noncomputable section

namespace Breakdown.FracCert.DecayPressureRep

open Breakdown.Freq Breakdown.SmoothFlow Breakdown.FracCert.WeakRegularInternal
open Breakdown.SmoothFlow.Internal.ConvProduct Breakdown.FracCert.DecayPowerInternal

private theorem multiplier_norm_le (i j : Fin 3) (ξ : Space) : ‖pressureMultiplier i j ξ‖ ≤ 1 := by
  unfold pressureMultiplier
  rw [Complex.norm_real, Real.norm_eq_abs, abs_neg]
  by_cases hξ : ξ = 0
  · subst hξ; simp
  have hn : 0 < ‖ξ‖ ^ 2 := by positivity
  rw [abs_div, abs_of_pos hn, div_le_one hn, abs_mul]
  have hi : |ξ i| ≤ ‖ξ‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ξ i
  have hj : |ξ j| ≤ ‖ξ‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ξ j
  rw [sq]
  exact mul_le_mul hi hj (abs_nonneg _) (norm_nonneg _)

private theorem multiplier_measurable (i j : Fin 3) : Measurable (pressureMultiplier i j) := by
  unfold pressureMultiplier
  fun_prop

theorem pressureRepresentation_of (h3 : SymbolL1OfMomentsStatement) :
    PressureRepresentationStatement := by
  intro α hα1 hα2 a U hU hM hD
  have hwm := (h3 U hM).1
  set f := cleanSymbol (symbolX U) with hfdef
  have hf : ∀ k, MemLp f 1 (weightL1Measure k) := memLp_clean U hwm
  have hsol : IsSolenoidalSymbol f := fun ξ => ⟨cleanSymbol_div _ ξ, cleanSymbol_conjSym _ ξ⟩
  have hfp : ∀ (k : ℕ) (l : Fin 3), MemLp (fun ξ => f ξ l) 1 (polyWeight k) :=
    fun k l => memLp_polyWeight_apply (hf k) l
  have hfi : ∀ l : Fin 3, Integrable (fun ξ => f ξ l) :=
    fun l => integrable_of_memLp_polyWeight (hfp 0 l)
  set F : Fin 3 → Fin 3 → Space → ℂ := fun i j => convC (fun ξ => f ξ i) (fun ξ => f ξ j)
    with hFdef
  have hFp : ∀ (k : ℕ) (i j : Fin 3), MemLp (F i j) 1 (polyWeight k) :=
    fun k i j => memLp_convC (hfp k i) (hfp k j)
  have hFi : ∀ i j, Integrable (F i j) := fun i j => integrable_of_memLp_polyWeight (hFp 0 i j)
  have hσFm : ∀ i j, AEStronglyMeasurable (fun ξ => pressureMultiplier i j ξ * F i j ξ) volume :=
    fun i j => (multiplier_measurable i j).aestronglyMeasurable.mul (hFi i j).aestronglyMeasurable
  have hσFi : ∀ i j, Integrable (fun ξ => pressureMultiplier i j ξ * F i j ξ) := fun i j =>
    (hFi i j).norm.mono' (hσFm i j) (Eventually.of_forall fun ξ => by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (multiplier_norm_le i j ξ)))
  refine ⟨F, fun i j => ?_, fun i j => ?_, fun y => ?_⟩
  · have hre : ∀ (l : Fin 3) (y : Space),
        (((profileField U y l : ℝ)) : ℂ) = 𝓕⁻ (fun ξ => f ξ l) y := by
      intro l y
      have hconjSym : ∀ ξ, f (-ξ) l = (starRingEnd ℂ) (f ξ l) := fun ξ => by
        rw [hfdef, cleanSymbol_conjSym]
        rfl
      have hc := freqTrInv_conj_symm (g := fun ξ => f ξ l) hconjSym y
      have e1 : profileField U y l = (𝓕⁻ (fun ξ => f ξ l) y).re := by
        unfold profileField
        rw [← physField_clean U, ← Freq.freqTrInv_coord (Breakdown.SmoothFlow.integrable_of_memLp_weight (hf 0))]
        rfl
      rw [e1]
      exact Complex.conj_eq_iff_re.1 hc
    have e : (fun y => ((profileField U y i * profileField U y j : ℝ) : ℂ)) = 𝓕⁻ (F i j) := by
      funext y
      rw [hFdef]
      simp only
      rw [freqTrInv_convC (hfi i) (hfi j), Complex.ofReal_mul, hre, hre]
    rw [e]
    exact transform_of _ (hFi i j)
  · refine ⟨hσFm i j, fun n => ?_⟩
    have hw : Integrable (fun ξ : Space => (1 + ‖ξ‖) ^ n * ‖F i j ξ‖) := by
      obtain ⟨hm, hl⟩ := (memLp_polyWeight_iff n).1 (hFp n i j)
      refine ⟨(Continuous.aestronglyMeasurable (by fun_prop)).mul hm.norm, ?_⟩
      unfold HasFiniteIntegral
      refine lt_of_le_of_lt (le_of_eq (lintegral_congr fun ξ => ?_)) hl
      rw [eNorm_mul, eNorm_norm, eNorm_of_nonneg (by positivity)]
      rfl
    refine hw.mono' ((Continuous.aestronglyMeasurable (by fun_prop)).mul (hσFm i j).norm)
      (Eventually.of_forall fun ξ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), norm_mul]
    have h1 : ‖ξ‖ ^ n ≤ (1 + ‖ξ‖) ^ n := pow_le_pow_left₀ (norm_nonneg _) (by linarith) n
    have h2 : ‖pressureMultiplier i j ξ‖ * ‖F i j ξ‖ ≤ ‖F i j ξ‖ :=
      mul_le_of_le_one_left (norm_nonneg _) (multiplier_norm_le i j ξ)
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  · have hae := PressureSingle.Internal.pressureSymbol_ae_eq (hf 1) hsol
    have hconv : ∀ i j : Fin 3, ∀ᵐ ξ ∂(volume : Measure Space),
        Integrable (fun η => f η i * f (ξ - η) j) := by
      intro i j
      filter_upwards [(hfi i).ae_convolution_exists (L := ContinuousLinearMap.mul ℂ ℂ) (hfi j)]
        with ξ hξ
      simpa [ConvolutionExistsAt] using hξ
    have hsplit : pressureSymbol f =ᵐ[volume]
        fun ξ => ∑ i, ∑ j, pressureMultiplier i j ξ * F i j ξ := by
      filter_upwards [hae, ae_all_iff.2 fun i => ae_all_iff.2 fun j => hconv i j] with ξ h1 h2
      rw [h1]
      unfold pressureBilinSymbol pressurePairTerm freqDot
      have hpt : ∀ η, (((‖ξ‖ ^ 2)⁻¹ : ℝ) : ℂ) *
          ((∑ k, ((ξ k : ℝ) : ℂ) * f η k) * (∑ k, ((ξ k : ℝ) : ℂ) * f (ξ - η) k)) =
          ∑ i, ∑ j, -(pressureMultiplier i j ξ * (f η i * f (ξ - η) j)) := by
        intro η
        rw [Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        unfold pressureMultiplier
        push_cast
        ring
      simp_rw [hpt]
      have hint : ∫ η, ∑ i, ∑ j, -(pressureMultiplier i j ξ * (f η i * f (ξ - η) j)) =
          ∑ i, ∑ j, -(pressureMultiplier i j ξ * F i j ξ) := by
        rw [integral_finsetSum (f := fun i η => ∑ j, -(pressureMultiplier i j ξ * (f η i * f (ξ - η) j)))
          Finset.univ (fun i _ => integrable_finsetSum _ fun j _ =>
            ((h2 i j).const_mul (pressureMultiplier i j ξ)).neg)]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [integral_finsetSum (f := fun j η => -(pressureMultiplier i j ξ * (f η i * f (ξ - η) j)))
          Finset.univ (fun j _ => ((h2 i j).const_mul (pressureMultiplier i j ξ)).neg)]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [integral_neg, integral_const_mul]
        rfl
      rw [hint]
      simp only [Finset.sum_neg_distrib, neg_neg]
    have hQ : profilePressure U y = (𝓕⁻ (pressureSymbol f) y).re := by
      unfold profilePressure physScalar
      rw [hfdef, pressure_clean U]
    rw [hQ, Real.fourierInv_congr_ae hsplit y,
      freqTrInv_sum (fun i => integrable_finsetSum _ fun j _ => hσFi i j) y, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [freqTrInv_sum (fun j => hσFi i j) y, Complex.re_sum]

end Breakdown.FracCert.DecayPressureRep
