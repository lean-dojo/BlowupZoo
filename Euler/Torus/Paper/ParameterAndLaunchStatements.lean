/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/PaperParameterAndLaunchStatements.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Amplification.LocalizedAmplitudeComparison
public import Euler.Torus.Phase.WaveProfile
public import Euler.Torus.Schedule.Growth

/-!
# Lemma 1.3, Lemma 3.1 and Lemma 6.1: the schedule, the wave profile and the first wave

## Motivation

From which schedule, which profile and which first wave does the construction start?
Three numbered results of the paper fix the data from which the construction starts, and this
module restates each in the form of the paper, in the numbering of the frozen manuscript.
Lemma 1.3 (Subsection 1.5, proved in Appendix C) says that the orders `q_j` of the schedule
(1.14) grow by at most one per step, tend to infinity, and leave the logarithmic gain
`L_{j+1} = 4 log λ_{j+2}` below `(log λ_{j-1})²`; the induction of Section 7 absorbs its losses
with this bound. Lemma 3.1 (Subsection 3.2) provides the profile `F_h` with slope one at the
origin and slope at least `-Ch` elsewhere, which keeps the pressure Hessian of a wave bounded
above. Lemma 6.1 (Subsection 6.1) says that the first wave over the stationary shear satisfies
the two conditions (5.5) and has strength about `λ^(1/4)` at time zero, so the induction can
start.

## The idea

For the schedule: the current order always stays admissible in the maximum of (1.14), so the
order is kept until the frequency reaches the next threshold `B(q_j + 1)`, and then it grows by
one. The frequencies increase to infinity, so every threshold is reached. The gain involves
three frequency steps, `L_{j+1} = 4 K_j K_{j+1} K_{j+2} log λ_{j-1}`, and the floor (1.13) for
`log B` bounds the product of the three exponents by `log λ_{j-1}`.

For the profile: the derivative `F_h'` is a narrow bump of width `h` and height one, minus its
mean, normalized to slope one at zero. Its negative part is of size `h`, so is `F_h`, and each
further derivative costs `h⁻¹`.

For the first wave: over the constant gradient `B_s` of the shear at the origin the amplitude
equation is `bₜ = -(Id - 2P_κ)B_s b`, and `Id - 2P_κ` is a reflection, so the logarithm of the
length of any solution changes at rate at most `|B_s|`. On an interval with `T|B_s| ≤ 1/8` any
two solutions therefore stay comparable within the factor `e^(1/4) ≤ 2`. The first coupling
starts at `2π` and the frame turns at rate at most `|B_s|`, so it stays above `π`.

## Main results

* **lemma** `TorusEuler.paperLemma13_slowOrders`: Lemma 1.3. For all sequences `freq`, `q` and
  every positive function `B` with `q 1 = 1`, `B 1 ≤ freq 0`, `freq (i+1) = (freq i)^K(q (i+1))`
  with `K(s) = 320 b (s + 1)`, `b ≥ 1`, with `q (i+2)` the largest `s ≤ q (i+1) + 1` such that
  `B s ≤ freq i`, and with `log B(s) ≥ 4 K(s+1)³`: `q (i+1) ≤ q (i+2) ≤ q (i+1) + 1`, `q → ∞`, and
  `4 log freq (i+3) ≤ (log freq i)²` for all `i`. Here `i = j - 1` in the paper's indices.
* **construction** `TorusEuler.paperLemma31_waveProfile`: Lemma 3.1. There are families `F_h`,
  `P_h`, `0 < h ≤ 1`, of smooth functions of period one and a constant `C` such that `F_h` is odd,
  `P_h' = F_h`, `P_h` has mean zero, `F_h'(0) = 1`, `-Ch ≤ F_h' ≤ 1`, `|F_h| ≤ Ch`, and
  `|∂ʲF_h| ≤ C_j h^(1-j)` for every `j ≥ 2`.
* **definition** `TorusEuler.PaperFirstWaveConclusion`: the conclusions of Lemma 6.1 for a first
  wave at the origin: the first condition of (5.5) for every `D ≥ 2` and every solution of the
  amplitude equation that is perpendicular to the wave vector, the second condition
  `ν(t, 0) ≥ D⁻¹` for every `D ≥ 2`, and `λ^(1/4)/2 ≤ |κ(0)| |a(0)| ≤ λ^(1/4)`.
* **family** `TorusEuler.paperLemma61_firstWave`: Lemma 6.1. For `0 < s ≤ 1`, `λ > 0` and
  `T |B_s| ≤ 1/8`, every first wave over the shear with tilt `s` on `[0, T]` at frequency `λ`
  (`TorusEuler.FirstWaveOrigin`) has these conclusions.
* **construction** `TorusEuler.paperLemma61_exists_firstWave`: for the same parameters and
  `T ≥ 0` such a first wave exists.

## Relations

Lemma 1.3 is assembled from `TorusEuler.frequencySchedule_order_steps` and
`TorusEuler.frequencySchedule_log_bound_of_maxima` (`Euler.Torus.Schedule.FrequencySchedule`)
and `TorusEuler.frequencySchedule_order_tendsto_atTop` (`Euler.Torus.Schedule.Growth`).
Lemma 3.1 is `TorusEuler.exists_waveProfile_bounds` (`Euler.Torus.Phase.WaveProfile`) with the two
families `TorusEuler.waveProfile` and `TorusEuler.wavePressurePrimitive` named as witnesses.
Lemma 6.1 collects `TorusEuler.FirstWaveOrigin.weighted_forward`,
`TorusEuler.FirstWaveOrigin.first_coupling_lower` and
`TorusEuler.FirstWaveOrigin.initial_strength`, and the existence is
`TorusEuler.firstWaveOrigin_exists` (all in `Euler.Torus.Launch.FirstWaveInitialization`). The
frame and its entries are `TorusEuler.MovingWaveVector.frame` and
`TorusEuler.MovingWaveVector.entry`. No other module uses these statements: the authors' ledger
lists them under Lemma 1.3, Lemma 3.1 and Lemma 6.1, and the main theorems use the working
results directly.

## What stays open

Lemma 1.3 is a statement about any sequences that satisfy the recurrences of (1.14); that such
sequences exist, for a function `B` that also bounds the constants of the estimates, is proved
in the folder `Schedule`. The paper asks that `B` be nondecreasing; this statement needs only
`B > 0` and the floor (1.13). In Lemma 6.1 the coupling is bounded below by `π`, which gives
`ν ≥ D⁻¹` for every `D ≥ 2`; the statement keeps the weaker form of the paper. The first wave is
the pair of wave vector and amplitude at the origin; its extension to the envelope is not part
of this module. The constants `C` and `C_j` of Lemma 3.1 are not given here.
-/

@[expose] public section

open Filter Set
open scoped ContDiff InnerProductSpace

namespace TorusEuler

/-- `cc:uf:tower:lem:slow-orders`, with `i = j - 1`. The gain `L_(j+1)` is
`4 * log (freq (i+3))` under the schedule in (1.14).

Statement (Lemma 1.3). Let `b ≥ 1`, let `B`, `freq` be real sequences and `q` a sequence of
natural numbers with `q 1 = 1` and `B 1 ≤ freq 0`. Assume `freq (i+1) = (freq i)^K(q (i+1))` with
`K(s) = 320 b (s + 1)`, that `q (i+2)` is the greatest `s` with `1 ≤ s ≤ q (i+1) + 1` and
`B s ≤ freq i`, that `B s > 0` for `s ≥ 1`, and that `4 K(s+1)³ ≤ log B(s)` for `s ≥ 1`, which is
(1.13). Then `q (i+1) ≤ q (i+2) ≤ q (i+1) + 1` for all `i`, `q` tends to infinity, and
`4 log freq (i+3) ≤ (log freq i)²` for all `i`, which is (1.15).

Use. The induction of Section 7 uses (1.15) to absorb powers of the gain into small powers of
the frequency; in Lean the working lemmas of the folder `Schedule` are used directly.

Proof. The floor gives `freq 0 > 1`, so the frequencies increase to infinity. The order steps
and their divergence follow from the maximum, and the bound for the gain from the product of
three exponents and the floor. -/
theorem paperLemma13_slowOrders (b : ℕ) (B freq : ℕ → ℝ) (q : ℕ → ℕ)
    (hb : 1 ≤ b) (hq : q 1 = 1) (hInitial : B 1 ≤ freq 0)
    (hFrequency : ∀ i, freq (i + 1) = freq i ^ frequencyExponent b (q (i + 1)))
    (hMaximum : ∀ i,
      IsGreatest {s | 1 ≤ s ∧ s ≤ q (i + 1) + 1 ∧ B s ≤ freq i} (q (i + 2)))
    (hPositive : ∀ s, 1 ≤ s → 0 < B s)
    (hFloor : ∀ s, 1 ≤ s → 4 * (frequencyExponent b (s + 1) : ℝ) ^ 3 ≤ Real.log (B s)) :
    (∀ i, q (i + 1) ≤ q (i + 2) ∧ q (i + 2) ≤ q (i + 1) + 1) ∧
      Tendsto q atTop atTop ∧ ∀ i, 4 * Real.log (freq (i + 3)) ≤ (Real.log (freq i)) ^ 2 := by
  have hbPos : 0 < b := hb
  have hLog : 0 < Real.log (B 1) :=
    (show 0 < 4 * (frequencyExponent b 2 : ℝ) ^ 3 by unfold frequencyExponent; positivity).trans_le
      (hFloor 1 le_rfl)
  have hFreq : 1 < freq 0 := ((Real.log_pos_iff (hPositive 1 le_rfl).le).1 hLog).trans_le hInitial
  have hMono := frequencySchedule_frequency_mono b q freq hb hFreq.le hFrequency
  have hGrowth := frequencySchedule_frequency_tendsto_atTop b q freq hb hFreq hFrequency
  refine ⟨frequencySchedule_order_steps B freq q hq hInitial hMono hMaximum,
    frequencySchedule_order_tendsto_atTop B freq q hq hInitial hMono hGrowth hMaximum, ?_⟩
  exact frequencySchedule_log_bound_of_maxima b q B freq (fun j => 4 * Real.log (freq (j + 1)))
    hb hq hInitial hFrequency (fun _ => rfl) hMaximum hPositive hFloor

/-- `cc:uf:exact:lem:profile`. Bounds are pointwise in phase, so each also
bounds the supremum over a period. Uniform constants are chosen after the
two profile families and before the scale and phase.

Statement (Lemma 3.1). There are two families of functions `F h`, `P h` and a constant `C > 0`
such that for every `0 < h ≤ 1`: `F h` is smooth, odd and of period one; `P h` is smooth, of
period one, of mean zero over a period, and its derivative is `F h`; the derivative of `F h` at
`0` is `1`; and at every phase `s`, `-C h ≤ (F h)'(s) ≤ 1` and `|F h s| ≤ C h`. Moreover for every
`j ≥ 2` there is `C_j > 0` with `|(F h)⁽ʲ⁾(s)| ≤ C_j h^(1-j)` for all such `h` and all `s`.

Use. `F h` is the profile of every wave, with `h = λ^(-1/2)`: the slope one at the origin gives
the rank-one gradient `a ⊗ κ`, and the lower bound for the slope bounds the pressure Hessian of
the wave from above.

Proof. The witnesses are the profile and its primitive constructed in
`Euler.Torus.Phase.WaveProfile`. -/
theorem paperLemma31_waveProfile :
    ∃ (F P : ℝ → ℝ → ℝ) (C : ℝ), 0 < C ∧
      (∀ h, 0 < h → h ≤ 1 →
        ContDiff ℝ ∞ (F h) ∧ Function.Odd (F h) ∧ Function.Periodic (F h) 1 ∧
        ContDiff ℝ ∞ (P h) ∧ Function.Periodic (P h) 1 ∧ phaseMean (P h) = 0 ∧
        (∀ s, HasDerivAt (P h) (F h s) s) ∧ deriv (F h) 0 = 1 ∧
        ∀ s, -C * h ≤ deriv (F h) s ∧ deriv (F h) s ≤ 1 ∧ ‖F h s‖ ≤ C * h) ∧
      ∀ j : ℕ, 2 ≤ j → ∃ Cj : ℝ, 0 < Cj ∧ ∀ h, 0 < h → h ≤ 1 → ∀ s,
        ‖iteratedDeriv j (F h) s‖ ≤ Cj * h ^ (1 - (j : ℤ)) := by
  obtain ⟨C, hC, hProfile, hDerivatives⟩ := exists_waveProfile_bounds
  exact ⟨waveProfile, wavePressurePrimitive, C, hC, hProfile, hDerivatives⟩

open MovingWaveVector in
/-- The two conditions in `cc:uf:tower:eq:wave-origin` are
expressed using the actual normalized weight and moving frame.

This is the conclusion of Lemma 6.1 for a first wave `w` at the origin over the stationary shear
with tilt `s`, on `[0, T]` at the frequency `freq`. `propagation` is the first condition of
(5.5) for every `D ≥ 2`: every solution `b` of the amplitude equation over `B_s` that is
perpendicular to the wave vector satisfies `|b(t)|/γ(t) ≤ D |b(t')|/γ(t')` for `t' ≤ t` in
`[0, T]`, with `γ = freq^(3/4) |a|`. `coupling` is the second: the first coupling `ν = E₁·B_s E₂`
in the frame of the wave is at least `D⁻¹` on `[0, T]`. `initialStrength` says that the strength
`|κ(0)| |a(0)|` lies between `freq^(1/4)/2` and `freq^(1/4)`. -/
structure PaperFirstWaveConclusion {s T freq : ℝ} (w : FirstWaveOrigin s T freq) : Prop where
  propagation : ∀ D : ℝ, 2 ≤ D → ∀ b : ℝ → Vec3,
    (∀ t ∈ Icc 0 T, HasDerivWithinAt b
      (affineWaveAmplitudeOperator (stationaryShearGradient s) (w.covector t) (b t)) (Icc 0 T) t) →
    (∀ t ∈ Icc 0 T, ⟪w.covector t, b t⟫_ℝ = 0) →
    ∀ {t' t : ℝ}, t' ∈ Icc 0 T → t ∈ Icc 0 T → t' ≤ t →
      let γ (u : ℝ) := freq ^ (3 / 4 : ℝ) * ‖w.amplitude u‖
      ‖b t‖ / γ t ≤ D * (‖b t'‖ / γ t')
  coupling : ∀ D : ℝ, 2 ≤ D → ∀ t ∈ Icc 0 T,
    D⁻¹ ≤ entry (frame w.covector w.amplitude t) (stationaryShearGradient s) 0 1
  initialStrength :
    freq ^ (1 / 4 : ℝ) / 2 ≤ ‖w.covector 0‖ * ‖w.amplitude 0‖ ∧
    ‖w.covector 0‖ * ‖w.amplitude 0‖ ≤ freq ^ (1 / 4 : ℝ)

/-- `cc:uf:base:lem:first` for the normalized first wave on the stationary shear.

Statement (Lemma 6.1): for `0 < s ≤ 1`, `freq > 0` and `T |B_s| ≤ 1/8`, every first wave `w` at the
origin over the stationary shear with tilt `s`, on `[0, T]` at the frequency `freq`, satisfies
the two conditions (5.5) for every `D ≥ 2` and has its strength at time zero between
`freq^(1/4)/2` and `freq^(1/4)`. With this the hypotheses of Section 5 hold for the first wave.
The forward comparison holds with the factor two on such a short interval, and the first
coupling stays at least `π ≥ 1 ≥ D⁻¹`. -/
theorem paperLemma61_firstWave {s T freq : ℝ} (w : FirstWaveOrigin s T freq)
    (hs : 0 < s) (hs₁ : s ≤ 1) (hf : 0 < freq)
    (hSmall : T * ‖stationaryShearGradient s‖ ≤ 1 / 8) : PaperFirstWaveConclusion w := by
  have hTilt : |s| ≤ 1 := by simpa only [abs_of_pos hs] using hs₁
  refine ⟨?_, ?_, w.initial_strength hf hSmall⟩
  · intro D hD b hb _ t' t ht' ht hTime
    exact w.weighted_forward hf hSmall hD ht' ht hTime hb
  · intro D hD t ht
    have hInv : D⁻¹ ≤ 1 := (inv_le_one₀ (zero_lt_two.trans_le hD)).2 (one_le_two.trans hD)
    have hPi : (1 : ℝ) ≤ Real.pi := by linarith only [Real.pi_gt_three]
    exact hInv.trans (hPi.trans (w.first_coupling_lower hf hTilt hSmall ht))

/-- The peak-normalized stationary-shear launch exists and satisfies the
first-wave lemma at every real positive carrier frequency.

Statement: for `0 < s ≤ 1`, `T ≥ 0`, `freq > 0` and `T |B_s| ≤ 1/8` there is a first wave at the
origin over the stationary shear with tilt `s`, with wave vector `freq · e₁` and amplitude along
`e₂` at time zero and with `max |a| = freq^(-3/4)` on `[0, T]`, that has the conclusions of
Lemma 6.1. So the lemma is not about an empty class. -/
theorem paperLemma61_exists_firstWave {s T freq : ℝ}
    (hs : 0 < s) (hs₁ : s ≤ 1) (hT : 0 ≤ T) (hf : 0 < freq)
    (hSmall : T * ‖stationaryShearGradient s‖ ≤ 1 / 8) :
    ∃ w : FirstWaveOrigin s T freq, PaperFirstWaveConclusion w := by
  obtain ⟨w⟩ := firstWaveOrigin_exists (s := s) hT hf
  exact ⟨w, paperLemma61_firstWave w hs hs₁ hf hSmall⟩

end TorusEuler
