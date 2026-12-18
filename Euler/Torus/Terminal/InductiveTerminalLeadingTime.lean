/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/InductiveTerminalLeadingTime.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Terminal.LeadingTime

/-!
# The time derivatives of the leading wave of each later step

The leading wave of each later step is bounded with its pressure and switching term in the time
norms weighted by the size of the seed.
`TorusEuler.InductiveEulerTip.SelectedLaterInput.exists_leadingTimeJetBudget`: if two coefficients
satisfy `TerminalMixedJetBound` with the amplitude `D^e`, `D = μ⁹`, and `|χ̃⁽ⁱ⁾| ≤ C i * μⁱ`, the
bound is `cost n * D^(e(q+1)+q+14) * λ^(-5/4)`. Here `μ`, `λ` are the old and new frequencies, `χ̃`
the switch, the coefficients those of the amplitude equation and of the pressure, and the radius
exponent is large. `Euler.Torus.Terminal.ScheduledProfileBounds` starts the recurrence with it.

## Motivation

The expansion of a step starts from the switched wave `V₁ = χ̃ A₁`, with `A₁ = g 𝐚 F_h` the
localized wave of the step, its pressure, and the switching term `χ̃' A₁`. Section 2 of the
auxiliary note states that these are bounded, in the norms `J_q` weighted by the size `γ` of the
seed, by a power of the frequency `μ` of the parent times `λ^(-5/4)`: the bound (5.22) of the
paper with time derivatives. Is that so for the wave that the induction selects at every step,
with a power of `μ` that does not depend on the number of label and phase derivatives nor on
the depth? This module proves it. The bound is the first row of the recurrence between the
levels in the time norms, for the auxiliary theorem on terminal smoothness.

## The idea

The estimate for the time derivatives of the wave of a general seed needs three inputs at
each time: the amplitude of the seed with its envelope, in the scaled label, relative to its
value at the origin; the time derivatives of the two coefficients of the amplitude equation
and of the pressure; and the derivatives of the switch. For the selected wave the first is the
bound that the main theorem already has, with the factor `D¹³`, `D = μ⁹`. The second is assumed
in the pointwise form `TerminalMixedJetBound` with the amplitude `D^e`, and the label length
`D^(-a)` absorbs the cost of label derivatives once `a` is at least the slope. The third is
`|χ̃⁽ⁱ⁾| ≤ C μⁱ ≤ C D^(q+1)`. The general estimate multiplies these: each of the `q` time
derivatives of the amplitude costs one factor `D^e`, the switch costs `D^(q+1)`, the seed
`D¹³`, and the pressure one more `D^e`. This gives the power `D^(e(q+1)+q+14)` in front of
`λ^(-5/4)`, and the constants depend on the orders only.

## Main results

* **family** `InductiveEulerTip.SelectedLaterInput.exists_leadingTimeJetBudget`: for every slope
  `p` there is a floor `A ≥ p` for the radius exponent such that, for all `q`, `e` and constants
  for the coefficients and the switch, there are constants `cost n` with the following
  property. For every selected later wave with radius exponent `a ≥ A`, if the generator of the
  amplitude equation and the coefficient of the pressure satisfy
  `TerminalMixedJetBound 0 T q p D (D^e)` on the slab of the step, and the derivatives of order
  `i ≤ q + 1` of the switch are at most a constant times `μⁱ`, then for every `n` the leading
  profile with `λ` times its pressure, and the switching term of the leading wave, are at most
  `cost n * D^(e(q+1)+q+14) * λ^(-5/4)` in the weighted time norm of order `q` at the order `n`.
* **definition** `InductiveEulerTip.SelectedLaterInput.leadingTimeParentPower`: the exponent
  `e (q + 1) + q + 14`.

## Relations

The theorem combines, from `Euler.Torus.Terminal.LeadingTime`,
`InductiveEulerTip.SelectedLaterInput.exists_scaledEnvelopedAmplitudeCost` (the seed),
`TerminalMixedJetBound.scaledActiveTimeJet_phaseJetBound` (the coefficients in the scaled label),
`LocalizedAmplitude.SeedOn.exists_activeScaledLeading_timeJetBounds` (the time derivatives of
the wave) and `LocalizedAmplitude.SeedOn.twistedLeading_timeJetSeminorm_bounds` (the norms of the
profiles). It is used in `ScheduledEulerConstruction.exists_scheduledProfileBounds`
(`Euler.Torus.Terminal.ScheduledProfileBounds`), where the hypotheses on the coefficients come
from `Euler.Torus.Terminal.ScheduledTransverseTime` and the hypothesis on the switch from
`InductiveEulerTip.SelectedLaterInput.exists_switchTimeJetBudget`.

## What stays open

The bounds for the two coefficients and for the switch are hypotheses. The second switching
term, `χ̃'` times the divergence correction of the wave, is not bounded here: it is bounded
with the divergence correction in `Euler.Torus.Terminal.ScheduledProfileBounds`. The first wave
of the construction, over the stationary shear, is not covered, and is not needed, because the
bounds are used for large steps only.
-/

@[expose] public section

open Set Filter
open scoped ContDiff

namespace TorusEuler.InductiveEulerTip.SelectedLaterInput

open LocalizedAmplitude

noncomputable section

open HierarchyTwistedProfile

/-- The degree in the old parent scale is independent of the label/phase
order and of the expansion depth. It is the exponent `e * (q + 1) + q + 14` of the parent scale
`D` in the bound for the time derivatives up to the order `q` of the leading wave, when the
coefficients of the amplitude equation and of the pressure have the amplitude `D ^ e`: `e * q`
for the `q` time derivatives of the amplitude, `e` for the pressure, `q + 1` for the switch and
`13` for the seed. -/
def leadingTimeParentPower (q e : ℕ) : ℕ := e * (q + 1) + q + 14

/-- The weights `T ^ i / i!` of the time norm are at most `1` when `0 ≤ T ≤ 1`. -/
private theorem terminalTimeJetWeight_le_one {T : ℝ} (hT : 0 ≤ T) (hT₁ : T ≤ 1) (i : ℕ) :
    terminalTimeJetWeight T i ≤ 1 := by
  unfold terminalTimeJetWeight
  have hFact : (1 : ℝ) ≤ i.factorial := by exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos i)
  exact (div_le_one (by positivity)).2 ((pow_le_one₀ hT hT₁).trans hFact)

/-- The `q + 1` weights of the time norm of order `q` sum to at most `q + 1` when `0 ≤ T ≤ 1`. -/
private theorem sum_terminalTimeJetWeight_le {T : ℝ} (hT : 0 ≤ T) (hT₁ : T ≤ 1) (q : ℕ) :
    ∑ i ∈ Finset.range (q + 1), terminalTimeJetWeight T i ≤ ((q + 1 : ℕ) : ℝ) :=
  calc
    _ ≤ ∑ _i ∈ Finset.range (q + 1), (1 : ℝ) :=
      Finset.sum_le_sum fun i _ => terminalTimeJetWeight_le_one hT hT₁ i
    _ = _ := by simp

set_option maxHeartbeats 1500000 in
/-- One fixed-order cost bounds the actual three leading rows of the
scheduled expansion. The coefficient cap and scalar switch bounds use the
same selected parent and later wave. Precisely: for every slope `p` there is `A ≥ p` such that
for all `q`, `e` and nonnegative sequences `Ccoeff`, `Cswitch` there are constants `cost n ≥ 0`
with the following property. Let `d` be the selected later wave at a tip of the construction,
with radius exponent `a ≥ A`, on the slab `[0, T]` of the new stage, with `μ` the frequency of
the parent, `D = μ ^ 9`, `freq` the new frequency, `M = (∇U) ∘ X` and `κ` the transported wave
vector. Suppose that the generator `gen` of the amplitude equation and the coefficient `pre` of
the pressure, built from `M` and `κ`, are smooth on the slab and satisfy
`TerminalMixedJetBound 0 T q p D (D ^ e) Ccoeff`, and that the derivatives of order `i ≤ q + 1`
of the switch are at most `Cswitch i * μ ^ i`. Then for every `n`, in the time norm of order `q`
built on the norm of order `n` weighted by the reciprocal of the size of the seed: the leading
profile plus `freq` times its pressure, and the switching term of the leading wave, are each at
most `cost n * D ^ leadingTimeParentPower q e * freq ^ (-5 / 4)`. This is the bound (5.22) of the
paper for the time derivatives, for the wave of every later step, and it starts the recurrence
between the levels in `ScheduledEulerConstruction.exists_scheduledProfileBounds`.

The proof applies the estimate for a seed,
`LocalizedAmplitude.SeedOn.exists_activeScaledLeading_timeJetBounds`, once with the switch and
once with its derivative as the multiplier in time, and then collects the powers of `D`. -/
theorem exists_leadingTimeJetBudget (p : ℕ) :
    ∃ A : ℕ, p ≤ A ∧ ∀ (q e : ℕ) (Ccoeff Cswitch : ℕ → ℝ),
      (∀ m, 0 ≤ Ccoeff m) → (∀ m, 0 ≤ Cswitch m) →
      ∃ cost : ℕ → ℝ, (∀ m, 0 ≤ cost m) ∧
      ∀ {P : InductiveEulerParameters} {j : ℕ} {tip : InductiveEulerTip P j}
        {Cenv : ℝ} {a : ℕ} (d : tip.SelectedLaterInput Cenv a), A ≤ a →
        let t₀ := tip.nextActivation
        let T := P.slab (j + 2) t₀
        let μ := P.frequency (j + 1)
        let D := μ ^ (9 : ℕ)
        let freq := P.frequency (j + 2)
        let r := d.window.physical.rate
        let M (t : ℝ) (x : Vec3) := fderiv ℝ (tip.parent.velocity t) (tip.parent.flow 0 t x)
        let κ (t : ℝ) (x : Vec3) := labelWaveVector tip.parent.flow 0 x d.carrier t
        let gen (t : ℝ) (x : Vec3) := affineWaveAmplitudeOperator (M t x) (κ t x)
        let pre (t : ℝ) (x : Vec3) := hierarchyRelayPressureAmplitudeCoefficient (M t x) (freq⁻¹ • κ t x)
        ContDiffOn ℝ ∞ (Function.uncurry gen) (Icc 0 T ×ˢ (univ : Set Vec3)) →
        ContDiffOn ℝ ∞ (Function.uncurry pre) (Icc 0 T ×ˢ (univ : Set Vec3)) →
        TerminalMixedJetBound 0 T q p D (D ^ e) Ccoeff gen →
        TerminalMixedJetBound 0 T q p D (D ^ e) Ccoeff pre →
        (∀ i ≤ q + 1, ∀ t, |iteratedDeriv i (waveSwitch t₀ r) t| ≤ Cswitch i * μ ^ i) →
        ∀ n : ℕ,
          let wV : Seminorm ℝ (HierarchyTwistedProfile T d.carrier Vec3) :=
            amplitudeSeminorm False d.radius d.width n d.time_pos
            tip.next_activation_nonnegative d.regularity.start_lt_end.le
            d.centerWeight d.centerWeight_continuous d.centerWeight_pos
          let V := timeJetSeminorm d.time_pos q wV d.leading.output.V
          let S := timeJetSeminorm d.time_pos q wV d.leading.leadingSwitch
          let wP : Seminorm ℝ (HierarchyTwistedProfile T d.carrier ℝ) :=
            amplitudeSeminorm False d.radius d.width n d.time_pos
            tip.next_activation_nonnegative d.regularity.start_lt_end.le
            d.centerWeight d.centerWeight_continuous d.centerWeight_pos
          let press := timeJetSeminorm d.time_pos q wP d.leading.output.p
          let R := cost n * D ^ leadingTimeParentPower q e * freq ^ (-5 / 4 : ℝ)
          V + freq * press ≤ R ∧ S ≤ R := by
  -- the bound for the seed with its envelope, and the estimate for the time derivatives of a wave
  obtain ⟨A₀, Cseed, _, hCseed, hSeed⟩ := exists_scaledEnvelopedAmplitudeCost
  refine ⟨max p A₀, le_max_left _ _, ?_⟩
  intro q e Ccoeff Cswitch hCcoeff hCswitch
  choose Eφ hEφ hJets using LocalizedAmplitude.SeedOn.exists_activeScaledLeading_timeJetBounds
  -- the constants of the conclusion, which depend on the orders only
  let G (n : ℕ) : ℝ := ∑ m ∈ Finset.range (n + 1), Ccoeff m
  let H : ℝ := ∑ m ∈ Finset.range (q + 2), Cswitch m
  let V (n : ℕ) := Eφ n * (2 : ℝ) ^ (q + 2*n) * H * Cseed n *
    (1 + (2 : ℝ) ^ q * (2 : ℝ) ^ n * G n) ^ q
  let L (n : ℕ) := (2 : ℝ) ^ (q+n) * G n * V n
  let fixed (n : ℕ) := ((q + 1 : ℕ) : ℝ) * ((hierarchyAdmissibleWords (Fin 4) n).card : ℝ)
  let cost (n : ℕ) := fixed n * (V n + L n)
  have hG (n : ℕ) : 0 ≤ G n := Finset.sum_nonneg (fun m _ => hCcoeff m)
  have hH : 0 ≤ H := Finset.sum_nonneg (fun m _ => hCswitch m)
  have hV (n : ℕ) : 0 ≤ V n := by
    have hφ := zero_le_one.trans (hEφ n)
    have hSeedN := zero_le_one.trans (hCseed n)
    have hGN := hG n
    dsimp only [V]
    positivity
  have hL (n : ℕ) : 0 ≤ L n := by
    dsimp only [L]
    exact mul_nonneg (mul_nonneg (by positivity) (hG n)) (hV n)
  refine ⟨cost, ?_, ?_⟩
  · intro n
    exact mul_nonneg (by dsimp only [fixed]; positivity) (add_nonneg (hV n) (hL n))
  intro P j tip Cenv a d ha t₀ T μ D freq r M κ gen pre hg hp hGen hPre hSwitch n wV VJ SJ wP PJ R
  have ht₀ : 0 ≤ t₀ := tip.next_activation_nonnegative
  have htT : t₀ < T := d.regularity.start_lt_end
  have hT : 0 < T := d.time_pos
  have hD : 1 ≤ D := one_le_two.trans d.parent_scale_ge_two
  have hD₀ : 0 ≤ D := zero_le_one.trans hD
  have hf : 1 ≤ freq := d.child_frequency_ge_one
  have hf₀ : 0 ≤ freq := zero_le_one.trans hf
  have hDμ : μ ≤ D := d.parent_frequency_le_scale
  have hμ : 1 ≤ μ := one_le_two.trans d.parent_frequency_ge_two
  let J := Icc t₀ T ×ˢ (univ : Set Vec3)
  let sc (x : ℝ × Vec3) := (x.1, d.radius • x.2)
  have hsc : ContDiff ℝ ∞ sc := contDiff_fst.prodMk (contDiff_snd.const_smul d.radius)
  have hmaps : MapsTo sc J (Icc 0 T ×ˢ (univ : Set Vec3)) :=
    fun x hx => ⟨⟨ht₀.trans hx.1.1, hx.1.2⟩, mem_univ _⟩
  -- the label length absorbs the cost of the label derivatives of the coefficients
  have hScale : d.radius * D ^ p ≤ 1 := d.radius_mul_parent_power ((le_max_left p A₀).trans ha)
  let Bgen := G n * D ^ e
  let Bamp := Cseed n * D ^ (13 : ℕ)
  let Bχ := H * D ^ (q+1)
  have hBgen : 0 ≤ Bgen := mul_nonneg (hG n) (pow_nonneg hD₀ _)
  have hBamp : 0 ≤ Bamp := mul_nonneg (zero_le_one.trans (hCseed n)) (pow_nonneg hD₀ _)
  have hBχ : 0 ≤ Bχ := mul_nonneg hH (pow_nonneg hD₀ _)
  -- the switch and its derivative are at most `H * D ^ (q + 1)` with their time derivatives
  have hχJ (i : ℕ) (hi : i ≤ q + 1) (t : ℝ) : ‖iteratedDeriv i (waveSwitch t₀ r) t‖ ≤ Bχ := by
    rw [Real.norm_eq_abs]
    refine (hSwitch i hi t).trans ?_
    have hHi : Cswitch i ≤ H := Finset.single_le_sum (f := Cswitch) (fun m _ => hCswitch m)
      (Finset.mem_range.mpr (by omega))
    have hpow : μ ^ i ≤ D ^ (q+1) := (pow_le_pow_left₀ (zero_le_one.trans hμ) hDμ i).trans
      (pow_le_pow_right₀ hD hi)
    exact mul_le_mul hHi hpow (pow_nonneg (zero_le_one.trans hμ) _) hH
  have hχs : ContDiff ℝ ∞ (deriv (waveSwitch t₀ r)) := by
    apply ContDiff.deriv'
    simpa using contDiff_waveSwitch t₀ r
  have hχsJ (i : ℕ) (hi : i ≤ q) (t : ℝ) : ‖iteratedDeriv i (deriv (waveSwitch t₀ r)) t‖ ≤ Bχ := by
    rw [← iteratedDeriv_succ']
    exact hχJ (i+1) (Nat.succ_le_succ hi) t
  -- the seed with its envelope in the scaled label, relative to its size at the origin
  have hA (t : ℝ) (ht : t ∈ Icc t₀ T) : PhaseJetBound n (‖d.selection.crossing.amplitude t‖ * Bamp)
      (d.seed.scaledEnvelopedAmplitude t) := hSeed d ((le_max_right p A₀).trans ha) n t ht
  let bV := Eφ n * (2 : ℝ) ^ (q + 2*n) * Bχ * Bamp *
    (1 + (2 : ℝ) ^ q * (2 : ℝ) ^ n * Bgen) ^ q
  let bP := (2 : ℝ) ^ (q+n) * Bgen * bV
  have hscOn : ContDiffOn ℝ ∞ sc J := hsc.contDiffOn
  have hgR : ContDiffOn ℝ ∞ (Function.uncurry (fun t x => gen t (d.radius • x))) J := by
    change ContDiffOn ℝ ∞ ((Function.uncurry gen) ∘ sc) J; exact hg.comp hscOn hmaps
  have hpR : ContDiffOn ℝ ∞ (Function.uncurry (fun t x => pre t (d.radius • x))) J := by
    change ContDiffOn ℝ ∞ ((Function.uncurry pre) ∘ sc) J; exact hp.comp hscOn hmaps
  -- the time derivatives of the two coefficients in the scaled label
  have hGenJ (t : ℝ) (ht : t ∈ Icc t₀ T) (i : ℕ) (hi : i ≤ q) :
      PhaseJetBound n Bgen (activeTimeJet t₀ T i (fun u x => gen u (d.radius • x)) t) :=
    TerminalMixedJetBound.scaledActiveTimeJet_phaseJetBound
      (q := q) (p := p) (e := e) (D := D) (ell := d.radius) (C := Ccoeff) (f := gen)
      hT ht₀ htT hD d.regularity.envelope_pos.le
      hScale hCcoeff hg hGen n hi ht
  have hPreJ (t : ℝ) (ht : t ∈ Icc t₀ T) (i : ℕ) (hi : i ≤ q) :
      PhaseJetBound n Bgen (activeTimeJet t₀ T i (fun u x => pre u (d.radius • x)) t) :=
    TerminalMixedJetBound.scaledActiveTimeJet_phaseJetBound
      (q := q) (p := p) (e := e) (D := D) (ell := d.radius) (C := Ccoeff) (f := pre)
      hT ht₀ htT hD d.regularity.envelope_pos.le
      hScale hCcoeff hp hPre n hi ht
  -- the time derivatives of the wave and of its pressure, for a smooth multiplier `χ` in time
  have hMid (t : ℝ) (ht : t ∈ Icc t₀ T) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
      (hχq : ∀ i ≤ q, ‖iteratedDeriv i χ t‖ ≤ Bχ) (i : ℕ) (hi : i ≤ q) :
      PhaseJetBound n (d.centerWeight t * (bV * freq ^ (-5 / 4 : ℝ)))
        (activeTimeJet t₀ T i (fun u =>
          scaledPhaseProfile d.radius d.width (fun x s => χ u • d.seed.leading d.width u x s)) t) ∧
      PhaseJetBound n (d.centerWeight t * (bP * freq ^ (-5 / 4 : ℝ)))
        (activeTimeJet t₀ T i (fun u => scaledPhaseProfile d.radius d.width
          (fun x s => freq * (χ u * d.seed.leadingPressure d.width u x s))) t) :=
    hJets n (t₀ := t₀) (T := T) (ell := d.radius) (D := D) (r := r) (freq := freq)
      (M := M) (κ := κ) (center := d.selection.crossing.amplitude) (w := d.seed)
      (Bamp := Bamp) (Bgen := Bgen) (Bpre := Bgen) (Bχ := Bχ)
      hf d.regularity q ht hχ hBamp hBgen hBgen hBχ hgR hpR (hGenJ t ht) (hPreJ t ht)
      hχq (hA t ht) i hi
  have hBV : 0 ≤ bV := by have := zero_le_one.trans (hEφ n); dsimp only [bV]; positivity
  have hBP : 0 ≤ bP := by dsimp only [bP]; positivity
  -- the three profiles in the weighted time norms: `χ` is the switch, then its derivative
  have HJ := LocalizedAmplitude.SeedOn.twistedLeading_timeJetSeminorm_bounds d.regularity d.carrier q n hf₀
    d.centerWeight_continuous d.centerWeight_pos
    (mul_nonneg hBV (Real.rpow_nonneg hf₀ _))
    (mul_nonneg hBP (Real.rpow_nonneg hf₀ _))
    (mul_nonneg hBV (Real.rpow_nonneg hf₀ _))
    (fun i hi t ht => (hMid t ht (contDiff_waveSwitch t₀ r)
      (fun k hk => hχJ k (hk.trans (Nat.le_succ q)) t) i hi).1)
    (fun i hi t ht => (hMid t ht (contDiff_waveSwitch t₀ r)
      (fun k hk => hχJ k (hk.trans (Nat.le_succ q)) t) i hi).2)
    (fun i hi t ht => (hMid t ht hχs (fun k hk => hχsJ k hk t) i hi).1)
  -- collect the powers of `D`: at most `D ^ leadingTimeParentPower q e`
  have hGrowth : 1 + (2 : ℝ) ^ q * (2 : ℝ) ^ n * Bgen ≤
      (1 + (2 : ℝ) ^ q * (2 : ℝ) ^ n * G n) * D ^ e := by
    rw [add_mul, one_mul]
    exact add_le_add (one_le_pow₀ hD) (le_of_eq (by dsimp only [Bgen]; ring))
  have hV' : bV ≤ V n * D ^ (e*q + q + 14) := by
    dsimp only [bV, Bχ, Bamp]
    calc
      _ ≤ Eφ n * (2 : ℝ) ^ (q + 2*n) * (H * D ^ (q+1)) * (Cseed n * D ^ (13 : ℕ)) *
          ((1 + (2 : ℝ) ^ q * (2 : ℝ) ^ n * G n) * D ^ e)^q :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) hGrowth q)
          (by have := zero_le_one.trans (hEφ n); have := zero_le_one.trans (hCseed n); positivity)
      _ = _ := by
        dsimp only [V]
        rw [mul_pow, ← pow_mul]
        have hpow : D ^ (e*q+q+14) = D ^ (e*q) * D ^ (q+1) * D ^ (13 : ℕ) := by
          rw [show e*q+q+14 = (e*q+(q+1))+13 by omega, pow_add, pow_add]
        rw [hpow]
        ring
  have hVcap : bV ≤ V n * D ^ leadingTimeParentPower q e :=
    hV'.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hD (by unfold leadingTimeParentPower; rw [Nat.mul_succ]; omega)) (hV n))
  have hPcap : bP ≤ L n * D ^ leadingTimeParentPower q e := by
    dsimp only [bP, Bgen]
    calc
      _ ≤ (2 : ℝ) ^ (q+n) * (G n * D ^ e) * (V n * D ^ (e*q+q+14)) :=
        mul_le_mul_of_nonneg_left hV' (by have hGN := hG n; positivity)
      _ = _ := by
        dsimp only [L]
        have hpow : D ^ leadingTimeParentPower q e = D ^ e * D ^ (e*q+q+14) := by
          rw [← pow_add]; congr 1; unfold leadingTimeParentPower; rw [Nat.mul_succ]; omega
        rw [hpow]
        ring
  -- the weights `T ^ i / i!` of the time norm are at most `1`, and there are `q + 1` of them
  have hCount :
      (∑ i ∈ Finset.range (q+1), terminalTimeJetWeight T i) *
          ((hierarchyAdmissibleWords (Fin 4) n).card : ℝ) ≤ fixed n :=
    mul_le_mul_of_nonneg_right (sum_terminalTimeJetWeight_le hT.le d.time_le_one q)
      (Nat.cast_nonneg _)
  have hfPow := Real.rpow_nonneg hf₀ (-5/4 : ℝ)
  have h1 := HJ.1.trans
    (mul_le_mul hCount (mul_le_mul_of_nonneg_right hVcap hfPow)
      (mul_nonneg hBV hfPow) (by dsimp only [fixed]; positivity))
  have h2 := HJ.2.1.trans
    (mul_le_mul hCount (mul_le_mul_of_nonneg_right hPcap hfPow)
      (mul_nonneg hBP hfPow) (by dsimp only [fixed]; positivity))
  have h3 := HJ.2.2.trans
    (mul_le_mul hCount (mul_le_mul_of_nonneg_right hVcap hfPow)
      (mul_nonneg hBV hfPow) (by dsimp only [fixed]; positivity))
  refine ⟨(add_le_add h1 h2).trans_eq ?_, h3.trans ?_⟩
  · dsimp only [R, cost]; ring
  · dsimp only [R, cost]
    calc
      _ ≤ fixed n * (((V n + L n) * D ^ leadingTimeParentPower q e) * freq ^ (-5 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (hL n)) (pow_nonneg hD₀ _)) hfPow)
          (by dsimp only [fixed]; positivity)
      _ = _ := by ring

end

end TorusEuler.InductiveEulerTip.SelectedLaterInput
