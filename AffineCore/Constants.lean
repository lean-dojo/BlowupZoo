/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import AffineCore.Design.Proofs.DesignParams.CompatibleInhabited
import AffineCore.Skeleton.Framework.StageAux.Stage1GainFloor
import AffineCore.Skeleton.Leaves.ConstsOfLetters
import Mathlib.Analysis.SumIntegralComparisons
import Constants.Propagate

/-!
# The numbers of the affine-core construction in the web of constants

## Motivation

The affine-core proof of Theorem 1 is analytic: every constant that has to be large or small
enough is a letter of `DesignParams` or `StageWindows` that the proof chooses. Lean fixes the
exponents of the schedule as definitions, and Lemma S bounds the growth of a stage through the
integral `I₀`. Which values does Lean fix, and how much does a layer grow in one stage? This
module puts these numbers into the web of constants (`Constants.Web`).

## The idea

The exponents of the schedule are definitions (`AffineCore.beta`, `thetaStarExp`, `gaugeExpN`,
`gaugeExpLog`, `levelGainExp`), so their values are theorems by definition. The direction of each
says which way a different value would make the bound that it enters stronger: the gradient
scale `N_m ^ β` and the amplitude cap `N_m ^ (-7/8)` are better with a larger exponent, the gauge
`Π_m = N_{m-1} ^ 4 (log N_m) ^ 10` and the level gain `Π_m ^ 5 N_m ^ (-7/8)` with a smaller one.

From stage `2` on, Lemma S bounds the logarithmic growth `log (|Θ_m(t_b)| / |Θ_m(t_a)|)` of the
new layer from its target time to its landing below by `1 + I₀ - ε`
(`StageAnalysis.PlusItem`), with `I₀ = ∫₀¹ dτ / ((1 + τ²/2)² (1 + τ))`. The library proves `I₀ ≥ 0`
(`DesignParams.CompatibleInhabited.I0_nonneg`), which is all that the window `G_lo < 1 + I₀` of the
witness windows needs, and the upper bounds `I₀ ≤ 1` and `I₀ ≤ log 2`. Here the integrand is
decreasing, so `I₀` is at least a lower Riemann sum, and eight steps give `I₀ ≥ 1/2`
(`I0_ge_half`); the growth `fb.core.growth` is a derivation of the lower bound `fb.core.I0.lo`. The
first stage grows by at least `1 + log 2` (`growth1_ge`).

## Main results

* The constants `fb.core.beta`, `fb.core.cap`, `fb.core.gaugeN`, `fb.core.gaugeLog` and
  `fb.core.gainPow`, the exponents of the schedule, with their values `1/8`, `7/8`, `4`, `10`
  and `5`.
* `I0_ge_half`: `1/2 ≤ I₀`, a value of `fb.core.I0.lo` beside `I0_nonneg`; the upper bounds
  `Skeleton.StageAux.I0_le_one` and `I0_le_log_two` are the values of `fb.core.I0.hi`.
* `growth_ge`: the derivation of `fb.core.growth`, the growth of a stage from the second on, as
  `1 + i` for every lower bound `i` of `I₀`.
* `growth1_ge`: the growth `fb.core.growth1` of the first stage is at least `1 + log 2`.
* `propagate_constants AffineCore.certified` proves the growth `3/2` of the later stages.

## Relations

The exponents are those of `AffineCore/Design/Statement/Schedule.lean`, `I₀` is defined in
`AffineCore/Design/Statement/Windows.lean`, and the growth bounds are clauses of
`StageAnalysis.PlusItem` (`AffineCore/Design/Statement/StageAnalysis.lean`), which
`StageAnalysis.Statement.proof` proves for the protocol of record. The growth constants quantify
over every readout with the facts `StageAnalysis.ReadoutFacts`, which the protocol of record has for
valid windows, an admissible compatible design (`DesignParams.CompatibleInhabited.proof`), small `ε`
and large `N₁`. Nothing in the library imports this module.

## What stays open

The letters of the design and of the windows are chosen in the proof, so they are no constants
here. The force bound `N_m ^ (-1/2)` of the cascade lemma (`Cascade.CascadeLemmaIii`), the ratio
`k_m ≤ Q_m / 120` of the derivative counts and the offset `q₀ ≥ 200` are numerals inside
statements, not definitions; a statement with the exponent as a parameter would make them
constants. The level gain `Π_m ^ 5 N_m ^ (-7/8) ≤ N₁ ^ (-3/4)` is proved for the numbers of the
schedule only, in a private lemma of `AffineCore.Interface.ThresholdExists`.
-/

open Real Set MeasureTheory

namespace AffineCore

/-! ### The exponents of the schedule -/

register_constant fb.core.beta
  "the exponent β of the gradient scale: stage m leaves a temperature gradient of order N_m ^ β"
  lower := beta

/-- The exponent of the gradient scale is `β = 1/8`. -/
@[bounds fb.core.beta] theorem beta_ge : (1 / 8 : ℝ) ≤ beta := le_of_eq rfl

register_constant fb.core.cap
  "the exponent of the amplitude cap |Θ_m| ≤ C_Θ N_m ^ (-7/8) and of the level gain" lower
  := thetaStarExp

/-- The exponent of the amplitude cap is `7/8`. -/
@[bounds fb.core.cap] theorem thetaStarExp_ge : (7 / 8 : ℝ) ≤ thetaStarExp := le_of_eq rfl

register_constant fb.core.gaugeN
  "the power of N_{m-1} in the gauge Π_m = N_{m-1} ^ 4 (log N_m) ^ 10 of Theorem A" upper
  := (gaugeExpN : ℝ)

/-- The power of `N_{m-1}` in the gauge is `4`. -/
@[bounds fb.core.gaugeN] theorem gaugeExpN_le : (gaugeExpN : ℝ) ≤ 4 := by norm_num [gaugeExpN]

register_constant fb.core.gaugeLog
  "the power of log N_m in the gauge Π_m = N_{m-1} ^ 4 (log N_m) ^ 10 of Theorem A" upper
  := (gaugeExpLog : ℝ)

/-- The power of `log N_m` in the gauge is `10`. -/
@[bounds fb.core.gaugeLog] theorem gaugeExpLog_le : (gaugeExpLog : ℝ) ≤ 10 := by
  norm_num [gaugeExpLog]

register_constant fb.core.gainPow
  "the power of the gauge in the level gain Π_m ^ 5 N_m ^ (-7/8) of the cascade" upper
  := (levelGainExp : ℝ)

/-- The power of the gauge in the level gain is `5`. -/
@[bounds fb.core.gainPow] theorem levelGainExp_le : (levelGainExp : ℝ) ≤ 5 := by
  norm_num [levelGainExp]

/-! ### The integral `I₀` and the growth of a stage -/

register_constant fb.core.I0.lo
  "a lower bound on the integral I₀ = ∫₀¹ dτ / ((1 + τ²/2)² (1 + τ)) of Lemma S" lower := I0
attribute [bounds fb.core.I0.lo] DesignParams.CompatibleInhabited.I0_nonneg

register_constant fb.core.I0.hi
  "an upper bound on the integral I₀ = ∫₀¹ dτ / ((1 + τ²/2)² (1 + τ)) of Lemma S" upper := I0
attribute [bounds fb.core.I0.hi] Skeleton.StageAux.I0_le_one

/-- `I₀ ≤ log 2`, the upper half of `Skeleton.StageAux.Stage1GainFloor.I0_pos_le`. -/
@[bounds fb.core.I0.hi] theorem I0_le_log_two : I0 ≤ Real.log 2 :=
  Skeleton.StageAux.Stage1GainFloor.I0_pos_le.2

/-- The integrand of `I₀` decreases on `[0, ∞)`: both factors of its denominator grow. -/
theorem I0_integrand_antitone :
    AntitoneOn (fun τ : ℝ ↦ ((1 + τ ^ 2 / 2) ^ 2)⁻¹ * (1 + τ)⁻¹) (Ici 0) := by
  intro a ha b hb hab
  have ha0 : 0 ≤ a := ha
  have hb0 : 0 ≤ b := hb
  have h1 : (1 + a ^ 2 / 2) ^ 2 ≤ (1 + b ^ 2 / 2) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by nlinarith [pow_le_pow_left₀ ha0 hab 2]) 2
  have h2 : 1 + a ≤ 1 + b := by linarith
  exact mul_le_mul (inv_anti₀ (by positivity) h1) (inv_anti₀ (by linarith) h2)
    (inv_nonneg.2 (by linarith)) (by positivity)

/-- `I₀ ≥ 1/2`: the integrand decreases, so `I₀` is at least the lower Riemann sum
`(1/8) ∑_{k=1}^{8} f(k/8)`, which is about `0.5086`. -/
@[bounds fb.core.I0.lo] theorem I0_ge_half : (1 / 2 : ℝ) ≤ I0 := by
  set g : ℝ → ℝ := fun τ ↦ ((1 + τ ^ 2 / 2) ^ 2)⁻¹ * (1 + τ)⁻¹ with hg
  have hI : I0 = ∫ τ in (0 : ℝ)..1, g τ := rfl
  have hanti : AntitoneOn (fun s : ℝ ↦ g (s / 8)) (Icc 0 (0 + ((8 : ℕ) : ℝ))) :=
    fun a ha b hb hab ↦ I0_integrand_antitone (mem_Ici.2 (by linarith [ha.1]))
      (mem_Ici.2 (by linarith [hb.1])) (by linarith)
  have hsum := hanti.sum_le_integral
  have hval : (4 : ℝ) ≤ ∑ i ∈ Finset.range 8, g ((0 + ((i + 1 : ℕ) : ℝ)) / 8) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, hg]
    norm_num
  have h8 : ∫ x in (0 : ℝ)..0 + ((8 : ℕ) : ℝ), g (x / 8) = 8 * I0 := by
    rw [intervalIntegral.integral_comp_div g (by norm_num : (8 : ℝ) ≠ 0), hI, smul_eq_mul]
    norm_num
  linarith

register_constant fb.core.growth
  "a lower bound g with g - ε ≤ log(|Θ_m(t_b)| / |Θ_m(t_a)|) for every stage m ≥ 2 of every \
    readout with the facts of Lemma S at the tolerance ε: the growth of the new layer from its \
    target time to its landing" lower
  mono (fun _ _ h hwv W P ε N1 k S hF m hm ↦
    (sub_le_sub_right hwv ε).trans (h W P ε N1 k S hF m hm))
  := fun g ↦ ∀ (W : StageWindows) (P : DesignParams) (ε N1 : ℝ) (k : ℕ → ℕ)
    (S : SkeletonReadout), StageAnalysis.ReadoutFacts W P ε N1 k S → ∀ m : ℕ, 2 ≤ m →
      g - ε ≤ Real.log (S.Pamp m (S.tB m) / S.Pamp m (S.tA m))

/-- The growth of a stage from the second on is at least `1 + i - ε` for every lower bound `i` of
`I₀`, by the clause `1 + I₀ - ε ≤ log (|Θ_m(t_b)| / |Θ_m(t_a)|)` of Lemma S. -/
@[derives fb.core.growth] theorem growth_ge (i : ℝ) (hi : fb.core.I0.lo.holds i) :
    fb.core.growth.holds (1 + i) := by
  intro W P ε N1 k S hF m hm
  obtain ⟨-, -, -, -, -, -, -, -, -, h, -⟩ := hF.plus m (by omega)
  have hi' : i ≤ I0 := hi
  linarith [(h hm).1]

register_constant fb.core.growth1
  "a lower bound on log(|Θ_1(t_b)| / |Θ_1(t_a)|), the growth of the first layer from its target \
    time to its landing, for every readout with the facts of Lemma S" lower
  mono (fun _ _ h hwv W P ε N1 k S hF ↦ hwv.trans (h W P ε N1 k S hF))
  := fun g ↦ ∀ (W : StageWindows) (P : DesignParams) (ε N1 : ℝ) (k : ℕ → ℕ)
    (S : SkeletonReadout), StageAnalysis.ReadoutFacts W P ε N1 k S →
      g ≤ Real.log (S.Pamp 1 (S.tB 1) / S.Pamp 1 (S.tA 1))

/-- The first layer grows by at least `1 + log 2` in logarithm from its target time to its
landing, by Lemma S. -/
@[bounds fb.core.growth1] theorem growth1_ge : fb.core.growth1.holds (1 + Real.log 2) := by
  intro W P ε N1 k S hF
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h, -⟩ := hF.plus 1 le_rfl
  exact (h rfl).1

propagate_constants AffineCore.certified

end AffineCore
