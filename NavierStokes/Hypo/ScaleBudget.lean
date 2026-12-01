/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import Euler.Construction
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Questions.NavierStokes

/-!
# The scales of the unforced Euler blowup against the linear damping of a Fourier mode

## Motivation

Question `unforced` (from Hou's second question), thought experiment `hypo` (the order of the
dissipation); one limit also bears on the question `zoom` (Hou's fifth question). The
construction of the unforced Euler blowup of level 6 bounds the growth of the wave packet of
each stage from below by a factor that is exponential in the scale parameter of the stage. How
does the damping of a Fourier mode by `-ν (-Δ)^s` compare with that growth, at the wavenumbers
of the packets?

## The idea

In the linear equation `∂ₜu = -ν (-Δ)^s u` a Fourier mode of wavenumber `K > 0` is multiplied
by `e^{-ν t K^{2s}}` in the time `t`. The packet of the stage `j` oscillates at time zero with a
wavenumber `K_j` whose logarithm is at least the scale parameter `x_{j-1}` of the stage divided
by the square of the stage index. The scale parameter grows faster than every power of the
stage index. So every positive power `K_j^{2s}` outgrows the scale parameter, the shear of the
parent packet and every fixed power of the frequency of the parent: their logarithms are of
lower order than `log K_j`. All limits for the scales of the paper are of this kind. Two
further statements hold for arbitrary sequences of scales and compare powers directly.

Level 6 of this repository is the unforced blowup of the Euler equations of the paper cited
below. Its construction adds, at the stage `j = J + n`, a wave packet of frequency `k_j` in the
labels of the parent flow, cut off to the ball of radius `ℓ_j`. So the packet oscillates with
the wavenumber `K_j = k_j / ℓ_j` times the length of the transported normal, which is one at
time zero. The packet is present from time zero. The proof bounds its amplitude before its
activation by `e^{-b x_{j-1}}` times its amplitude at its target time, up to powers of the other
scales ((4.12) of the paper, with an absolute constant `b > 0`; the Lean construction has
`b = 1/8`, `sigma_exponential_bound` in `Euler/Construction/Scales/Costs/PressureHessian.lean`),
where `x_{j-1}` is the scale parameter of the stage (`scaleSequence J X n`). This factor makes
the oscillating part of the initial increments summable in every Sobolev norm; the mean part
has a separate estimate, without such a factor.

The number `dampingExponent ν s t K = ν t K^{2s}` is the exponent of the linear damping. The
module compares it, at the wavenumbers `K_j` that the packets have at time zero and at
`K_{j+1}/k_j^C`, with the scale parameter and with the other scales. (In the leading model of a
packet the factor is `exp(-ν ∫₀ᵗ (K_j |m(r)|)^{2s} dr)`, `m` the transported normal; it equals
`e^{-ν t K_j^{2s}}` when `|m| = 1` throughout, and not in general. No statement of this file
bounds `m`.) The module is arithmetic on the sequences (5.3) of the paper, which are
definitions of the library:
`x_j = j² x_{j-1}`, `log k_j = x_{j-1}/j²`, `log ℓ_j⁻¹ = x_{j-1}/j^{7/2}`, `log h_j = x_{j-1}/j⁵`.
The lemmas `isLittleO_log_scale`, `isLittleO_log_shear` and `isLittleO_log_frequency_succ` say
that the logarithms of the scale parameter, of the shear and of the frequency of the previous
stage are small against the logarithm `x_{j-1}/j²` of the frequency (`logFrequency`), and
`tendsto_mul_sub_atTop_of_isLittleO` turns such comparisons into the limits.

## Main results

In the first nine statements the first stage is `J ≥ 1`, the base scale is `X > 0` (`X ≥ 1`
where stated), `ν, s, t > 0`, and the stage of the index `n` is `j = J + n`. They are statements
about numbers, for a family of scales that contains the scales of the Lean construction. The
tenth is the first of them for those scales.

* **family** `NavierStokes.Hypo.tendsto_dampingExponent_div_scale`: `ν t K_j^{2s} / x_{j-1} → ∞`,
  where `K_j = k_j/ℓ_j` is the wavenumber of the packet of stage `j` at time zero and `x_{j-1}`
  its scale parameter.
* **family** `NavierStokes.Hypo.tendsto_scale_sub_dampingExponent`:
  `B x_{j-1} - ν t K_j^{2s} → -∞` for every real `B`.
* **family** `NavierStokes.Hypo.tendsto_dampingExponent_div_shear_mul_scale`:
  `ν t (K_{j+1}/k_j^C)^{2s} / (h_j x_j) → ∞` for every fixed real `C`, where `k_j` and `h_j` are
  the frequency and the shear of the parent packet. The limit survives the loss of any fixed
  power of the parent frequency and the division by the shear.
* **family** `NavierStokes.Hypo.tendsto_dampingExponent_div_scale_of_loss`:
  `ν t (K_{j+1}/k_j^C)^{2s} / x_j → ∞`: the loss of a fixed power of the frequency of the parent
  packet does not change the first limit.
* **family** `NavierStokes.Hypo.tendsto_dampingExponent_sub_growth` (for `X ≥ 1`):
  `ν t (K_{j+1}/k_j^C)^{2s} - G h_j - B x_j → ∞` for all real `C`, `G`, `B`.
* **family** `NavierStokes.Hypo.tendsto_dampingRate_div_sqrt_shear`: `ν K_{j+1}^{2s} / √h_j → ∞`,
  a comparison of the damping rate with the square root of the shear of the parent.
* **family** `NavierStokes.Hypo.tendsto_wavenumber_mul_timeWidth_pow` (for `X ≥ 1`):
  `K_j W_{j+1}^p → ∞` for every natural number `p`, where `W_{j+1} = 3 x_{j+1} x_j / √h_j` is the
  time width of the next stage; the horizon of the stage `j` is `t_j + 2 W_{j+1}`. The
  wavelength of the packet `j` is eventually below every such power of that time width.
* **family** `NavierStokes.Hypo.tendsto_log_rpow_div_scale`: `(log K_j)^γ / x_{j-1} → 0` for
  every fixed `γ ≤ 1`.
* **family** `NavierStokes.Hypo.tendsto_log_rpow_div_scale_atTop`: for every fixed `γ > 1` the
  same quotient tends to infinity.
* **construction** `NavierStokes.Hypo.constructionScales_overdamped`: the first limit for the
  scales that the construction of level 6 selects (`EulerPacketInduction.constructionScales`).
  They have `J ≥ 1` and `X ≥ 1` (`NavierStokes.Hypo.one_le_constructionScales_stage`,
  `NavierStokes.Hypo.one_le_constructionScales_base`), so every limit above holds for them.

Two statements are about every choice of scales, not only (5.3): arbitrary real sequences
`x_n → ∞`, `k_n`, `ℓ_n` and numbers `a, s, B > 0`. Let the localization length be at most a
negative power of the scale parameter, `ℓ_n⁻¹ ≥ x_n^a`, and let the damping exponent of the
packets be at most a fixed multiple of the scale parameter, `(k_n/ℓ_n)^{2s} ≤ B x_n` (a damping
budget), both from some stage on.

* **general lemma** `NavierStokes.Hypo.order_le_of_budget`: if also `k_n ≥ 1` from some stage on,
  then `2 a s ≤ 1`. For larger orders the two conditions exclude each other for such frequencies.
* **general lemma** `NavierStokes.Hypo.tendsto_mean_majorant_of_budget`: if also `k_n > 0` from some
  stage on, then `k_n⁻² ℓ_n^{-m} → ∞` for every real `m` with `a s (m + 2) > 1`. This is the factor
  `ℓ^{-m} k⁻²` of the bound (3.17) of the paper for the mean part of the initial increment in
  `H^m`. It is a statement about the bound, not about the increment.

## Relations

Used here: the scales (5.3) of level 6, `Euler.PacketSourceScaleChoice.scaleSequence`,
`Euler.PacketSourceScaleSequence.frequency`, `Euler.PacketSourceScaleSequence.supportScale`,
`Euler.PacketSourceScaleSequence.shear` and `Euler.PacketSourceScaleSequence.timeWidth`; the
growth lemmas `Euler.Scale.quadratic_growth_pos`, `Euler.Scale.polynomial_over_growth_summable`
and `Euler.Scale.polynomial_log_over_growth_summable` of
`Euler/Construction/Scales/Recurrence.lean`; the selected scales
`EulerPacketInduction.constructionScales`.

Inside the module the links are proofs:

* `NavierStokes.Hypo.tendsto_scale_sub_dampingExponent` and
  `NavierStokes.Hypo.constructionScales_overdamped` are corollaries of
  `NavierStokes.Hypo.tendsto_dampingExponent_div_scale`.
* `NavierStokes.Hypo.tendsto_dampingExponent_div_scale_of_loss`,
  `NavierStokes.Hypo.tendsto_dampingExponent_sub_growth` and
  `NavierStokes.Hypo.tendsto_dampingRate_div_sqrt_shear` are corollaries of
  `NavierStokes.Hypo.tendsto_dampingExponent_div_shear_mul_scale`.
* `NavierStokes.Hypo.tendsto_log_rpow_div_scale` is a corollary of
  `NavierStokes.Hypo.tendsto_log_wavenumber_div_scale` (`log K_j / x_{j-1} → 0`).
* `NavierStokes.Hypo.order_le_of_budget` is the case `m = 0` of
  `NavierStokes.Hypo.tendsto_mean_majorant_of_budget`.

The first limit `NavierStokes.Hypo.tendsto_dampingExponent_div_scale` has its own proof here.
`NavierStokes/Hypo/Relations.lean` proves its statement again as the case `C = 0` of
`NavierStokes.Hypo.tendsto_dampingExponent_div_scale_of_loss` (with `recovers`).

Used later: `NavierStokes/Hypo/Amplitude.lean`. With the growth bound
`NavierStokes.Hypo.IsDampedAmplitude.norm_le`, the limit
`NavierStokes.Hypo.tendsto_dampingExponent_sub_growth` gives
`NavierStokes.Hypo.eventually_amplitude_le` about the leading amplitude equation of a packet at
the scales (5.3) with `X ≥ 1`: if the gradient of the parent is at most `G h_j` and the
transported normal stays above `k_j^{-C}`, so that the damping rate is at least
`ν (K_{j+1}/k_j^C)^{2s}`, then on a time interval `[0, T]`, `T ≤ 1`, every solution is at every
time `t ≥ t₀ > 0` at most `e^{-B x_j}` times its size at time zero, for every `B`, from some
stage on. The two bounds are hypotheses.

In the literature: `NavierStokes.Hypo.tendsto_dampingRate_div_sqrt_shear` is the situation of
Remark 3.2 of Santibáñez-Leal for the scales (5.3), where the frequency exceeds every power of
the shear (see the references).

## What stays open

These are statements about numbers: the wavenumbers and scale parameters of the construction,
and the exponent of the linear damping of one Fourier mode.

* They do not say that a solution of a dissipative equation exists, is damped, or stays
  regular.
* No statement of this file bounds the transported normal `m`. At a later time the leading
  wavenumber of the packet is `K_j |m(t)|`. To apply the limits with a loss to it a lower bound
  `|m| ≥ k_j^{-C}` in a dissipative flow is needed, and it is not proved.
* An upper bound of the form `e^{B x_{j-1}}` for the amplification of a packet is not a theorem
  of the library. The construction bounds the amplification from below by `e^{x_{j-1}/8}`, up
  to powers of the other scales.
* A damping exponent which is a fixed power `γ ≤ 1` of `log K` is negligible against the scale
  parameter. This does not show that a logarithmic dissipation preserves the construction.
* Except `order_le_of_budget` and `tendsto_mean_majorant_of_budget`, the statements are not
  about other choices of the scales. No limit is uniform as `ν` or `s` tends to zero.
* Which exponent `a` the localization condition (4.5) of the paper gives is a reading of the
  paper, not a Lean statement. With the exponents `a < 141` of that reading, the two
  conditions of `order_le_of_budget` cannot hold together for any `s > 1/282` when the
  frequencies are at least one. This is an incompatibility of two conditions on sequences;
  `1/282` is not a threshold for the fluid equations.
* `tendsto_mean_majorant_of_budget` is about the factor `ℓ^{-m} k⁻²` of the bound (3.17), not
  about the increment: it does not say that the increments or the data diverge.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 5.2, the scales (5.3) and the time widths (5.7); (3.17), (4.5), (4.12) and (4.22).
* F. Santibáñez-Leal, *How much dissipation can a multiscale layer cascade carry?*, Zenodo,
  [doi:10.5281/zenodo.24231927](https://doi.org/10.5281/zenodo.24231927) (14 November 2026, not
  refereed). For forced layer cascades whose frequencies are a power `p` of the background
  gradient and whose layers grow at a rate that is a power `γ` of it, growth at every stage
  bounds the order of the dissipation (Theorem 3.1), and no positive order is admissible when
  `p` is unbounded along the stages (Remark 3.2). `tendsto_dampingRate_div_sqrt_shear` is that
  situation for the scales (5.3), where the frequency exceeds every power of the shear.
* D. Córdoba, L. Martínez-Zoroa and F. Zheng, *Finite time blow-up for the hypodissipative Navier
  Stokes equations with a force in `L¹_t C^{1,ε}_x ∩ L^∞_t L²_x`*,
  [arXiv:2407.06776](https://arxiv.org/abs/2407.06776), Section 1.2: the dissipation rate of a
  layer must not exceed the stretching rate of the previous one, and a construction with
  exponentially separated frequencies does not grow under a diffusion of any order.
-/

noncomputable section

open Filter Real Asymptotics
open scoped Topology
open Euler.PacketSourceScaleSequence Euler.PacketSourceScaleChoice Euler.Scale

namespace NavierStokes.Hypo

variable {J : ℕ} {X : ℝ}

/-! ### The wavenumber of a packet and the damping exponent

In the lemmas about the scales (5.3) the first stage is `J ≥ 1` and the base scale is `X > 0`
(`X ≥ 1` where stated); the stage of the index `n` is `j = J + n`, with scale parameter
`x_{j-1} = scaleSequence J X n`. -/

/-- The logarithm `x_{j-1}/j²` of the frequency `k_j` of the packet of stage `j = J + n`. The
lemmas `isLittleO_log_scale`, `isLittleO_log_shear` and `isLittleO_log_frequency_succ` compare it
with the logarithms of the scale parameter, of the shear, and of the frequency of the previous
stage. -/
def logFrequency (J : ℕ) (X : ℝ) (n : ℕ) : ℝ :=
  scaleSequence J X n / ((J + n : ℕ) : ℝ) ^ 2

/-- The wavenumber `K_j = k_j/ℓ_j` of the packet of stage `j = J + n` at time zero: the frequency
`k_j` in the labels `y`, divided by the localization length `ℓ_j` of `a = ℓ_j y`. -/
def wavenumber (J : ℕ) (X : ℝ) (n : ℕ) : ℝ :=
  frequency J X n / supportScale J X n

/-- The number `ν t K^{2s}`. For a wavenumber `K > 0` it is the exponent of the factor
`e^{-ν t K^{2s}}` by which the linear flow of `∂ₜu = -ν (-Δ)^s u` multiplies a Fourier mode of
wavenumber `K` in the time `t`. -/
def dampingExponent (ν s t K : ℝ) : ℝ :=
  ν * t * K ^ (2 * s)

/-- The scale parameters are positive. -/
theorem scaleSequence_pos (hJ : 1 ≤ J) (hX : 0 < X) (n : ℕ) : 0 < scaleSequence J X n :=
  quadratic_growth_pos J hJ (scaleSequence J X) hX (scaleSequence_succ J X) n

/-- The stage index is positive. -/
theorem stage_pos (hJ : 1 ≤ J) (n : ℕ) : (0 : ℝ) < ((J + n : ℕ) : ℝ) := by
  exact_mod_cast (show 0 < J + n by omega)

/-- The logarithm of the frequency is positive. -/
theorem logFrequency_pos (hJ : 1 ≤ J) (hX : 0 < X) (n : ℕ) : 0 < logFrequency J X n :=
  div_pos (scaleSequence_pos hJ hX n) (pow_pos (stage_pos hJ n) 2)

/-- The shear is at least one. -/
theorem one_le_shear (hJ : 1 ≤ J) (hX : 0 < X) (n : ℕ) : 1 ≤ shear J X n := by
  apply one_le_exp
  exact div_nonneg (scaleSequence_pos hJ hX n).le (pow_nonneg (stage_pos hJ n).le 5)

/-- The damping exponent of a nonnegative wavenumber is nonnegative for `ν, t ≥ 0`. -/
theorem dampingExponent_nonneg {ν t : ℝ} (hν : 0 ≤ ν) (ht : 0 ≤ t) (s : ℝ) {K : ℝ}
    (hK : 0 ≤ K) : 0 ≤ dampingExponent ν s t K :=
  mul_nonneg (mul_nonneg hν ht) (rpow_nonneg hK _)

/-- The wavenumber of a packet is positive. -/
theorem wavenumber_pos (J : ℕ) (X : ℝ) (n : ℕ) : 0 < wavenumber J X n :=
  div_pos (exp_pos _) (exp_pos _)

/-- `log K_j = x_{j-1}/j² + x_{j-1}/j^{7/2}`. -/
theorem log_wavenumber (J : ℕ) (X : ℝ) (n : ℕ) :
    log (wavenumber J X n) =
      logFrequency J X n + scaleSequence J X n / ((J + n : ℕ) : ℝ) ^ (7 / 2 : ℝ) := by
  have hk : 0 < frequency J X n := exp_pos _
  have hl : 0 < supportScale J X n := exp_pos _
  rw [wavenumber, log_div hk.ne' hl.ne']
  simp only [frequency, supportScale, log_exp, logFrequency]
  ring

/-- The logarithm of the frequency is at most the logarithm of the wavenumber. -/
theorem logFrequency_le_log_wavenumber (hJ : 1 ≤ J) (hX : 0 < X) (n : ℕ) :
    logFrequency J X n ≤ log (wavenumber J X n) := by
  rw [log_wavenumber]
  exact le_add_of_nonneg_right
    (div_nonneg (scaleSequence_pos hJ hX n).le (rpow_nonneg (stage_pos hJ n).le _))

/-! ### What is small against the logarithm of the frequency -/

/-- `x_{j-1}/j^A → ∞` for every natural number `A`: the scale parameter outgrows every such power
of the stage index. -/
theorem tendsto_scaleSequence_div_pow (hJ : 1 ≤ J) (hX : 0 < X) (A : ℕ) :
    Tendsto (fun n ↦ scaleSequence J X n / ((J + n : ℕ) : ℝ) ^ A) atTop atTop := by
  have hs := (polynomial_over_growth_summable J hJ (scaleSequence J X) hX
    (scaleSequence_succ J X) A).tendsto_atTop_zero
  have hpos : ∀ᶠ n in atTop, ((J + n : ℕ) : ℝ) ^ A / scaleSequence J X n ∈ Set.Ioi (0 : ℝ) :=
    Eventually.of_forall fun n ↦ div_pos (pow_pos (stage_pos hJ n) A) (scaleSequence_pos hJ hX n)
  have h := (tendsto_nhdsWithin_iff.mpr ⟨hs, hpos⟩).inv_tendsto_nhdsGT_zero
  refine h.congr fun n ↦ ?_
  simp only [Pi.inv_apply, inv_div]

/-- The logarithm of the frequency tends to infinity. -/
theorem tendsto_logFrequency (hJ : 1 ≤ J) (hX : 0 < X) :
    Tendsto (logFrequency J X) atTop atTop :=
  tendsto_scaleSequence_div_pow hJ hX 2

/-- A sequence of the form `c_j · x_{j-1}/j²` with `c_j → 0` is small against `x_{j-1}/j²`. -/
theorem isLittleO_logFrequency_mul {c : ℕ → ℝ} (hc : Tendsto c atTop (𝓝 0)) :
    (fun n ↦ logFrequency J X n * c n) =o[atTop] logFrequency J X := by
  have h := (isBigO_refl (logFrequency J X) atTop).mul_isLittleO ((isLittleO_one_iff ℝ).mpr hc)
  simpa only [mul_one] using h

/-- The logarithm of the scale parameter is small against the logarithm of the frequency:
`log x_{j-1} = o(x_{j-1}/j²)`. -/
theorem isLittleO_log_scale (hJ : 1 ≤ J) (hX : 0 < X) :
    (fun n ↦ log (scaleSequence J X n)) =o[atTop] logFrequency J X := by
  have hs := (polynomial_log_over_growth_summable J hJ (scaleSequence J X) hX
    (scaleSequence_succ J X) 2).tendsto_atTop_zero
  refine (isLittleO_iff_tendsto' (Eventually.of_forall fun n h ↦ ?_)).mpr ?_
  · exact absurd h (logFrequency_pos hJ hX n).ne'
  · rw [tendsto_zero_iff_abs_tendsto_zero]
    refine hs.congr fun n ↦ ?_
    have hx := scaleSequence_pos hJ hX n
    have hj := stage_pos hJ n
    simp only [Function.comp_apply, logFrequency, abs_div, abs_of_pos (div_pos hx (pow_pos hj 2))]
    field_simp

/-- The powers `j^{-A}`, `A ≥ 1`, of the stage index tend to zero. -/
theorem tendsto_stage_inv_pow (J : ℕ) {A : ℕ} (hA : A ≠ 0) :
    Tendsto (fun n : ℕ ↦ (((J + n : ℕ) : ℝ) ^ A)⁻¹) atTop (𝓝 0) := by
  have h := (stage_inv_tendsto_zero J).pow A
  simpa only [inv_pow, zero_pow hA] using h

/-- The logarithm `x_{j-1}/j⁵` of the shear `h_j` is small against the logarithm of the frequency
`k_j` of the same stage. -/
theorem isLittleO_log_shear (hJ : 1 ≤ J) :
    (fun n ↦ log (shear J X n)) =o[atTop] logFrequency J X := by
  refine (isLittleO_logFrequency_mul (tendsto_stage_inv_pow J (A := 3) (by norm_num))).congr_left
    fun n ↦ ?_
  have hj := stage_pos hJ n
  simp only [shear, log_exp, logFrequency]
  field_simp

/-- The logarithm of the frequency `k_j` of a stage is small against the logarithm of the
frequency `k_{j+1}` of the next stage. -/
theorem isLittleO_log_frequency_succ (hJ : 1 ≤ J) :
    (fun n ↦ log (frequency J X n)) =o[atTop] fun n ↦ logFrequency J X (n + 1) := by
  have hc : Tendsto (fun n : ℕ ↦ 4 * (((J + n : ℕ) : ℝ) ^ 2)⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_stage_inv_pow J (A := 2) (by norm_num)).const_mul 4
  have hq : Tendsto (fun n : ℕ ↦ ((J + (n + 1) : ℕ) : ℝ) ^ 2 / ((J + n : ℕ) : ℝ) ^ 4)
      atTop (𝓝 0) := by
    refine squeeze_zero (fun n ↦ by positivity) (fun n ↦ ?_) hc
    have hj := stage_pos hJ n
    have h1 : (1 : ℝ) ≤ ((J + n : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ J + n by omega)
    have hs : ((J + (n + 1) : ℕ) : ℝ) = ((J + n : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [hs, div_le_iff₀ (pow_pos hj 4)]
    have : 4 * (((J + n : ℕ) : ℝ) ^ 2)⁻¹ * ((J + n : ℕ) : ℝ) ^ 4 = 4 * ((J + n : ℕ) : ℝ) ^ 2 := by
      field_simp
    rw [this]
    nlinarith
  have h := (isBigO_refl (fun n ↦ logFrequency J X (n + 1)) atTop).mul_isLittleO
    ((isLittleO_one_iff ℝ).mpr hq)
  simp only [mul_one] at h
  refine h.congr_left fun n ↦ ?_
  have hj := stage_pos hJ n
  have hj1 := stage_pos hJ (n + 1)
  simp only [frequency, log_exp, logFrequency, scaleSequence_succ]
  field_simp

/-- If `L → ∞`, `L ≤ f` eventually and `e = o(L)`, then `σ f - e → ∞` for every `σ > 0`. -/
theorem tendsto_mul_sub_atTop_of_isLittleO {L f e : ℕ → ℝ} {σ : ℝ} (hσ : 0 < σ)
    (hL : Tendsto L atTop atTop) (hLf : ∀ᶠ n in atTop, L n ≤ f n) (he : e =o[atTop] L) :
    Tendsto (fun n ↦ σ * f n - e n) atTop atTop := by
  have hq : Tendsto (fun n ↦ σ - e n / L n) atTop (𝓝 σ) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub he.tendsto_div_nhds_zero
  have hp := hL.atTop_mul_pos hσ hq
  refine tendsto_atTop_mono' atTop ?_ hp
  filter_upwards [hLf, hL.eventually_gt_atTop 0] with n hn hpos
  have : L n * (σ - e n / L n) = σ * L n - e n := by field_simp
  rw [this]
  nlinarith

/-! ### The damping exponent against the scale parameter and the shear -/

/-- The quotient of the damping exponent of a mode of wavenumber `K / D` by `x`, as an
exponential. -/
theorem dampingExponent_div (ν s t : ℝ) {K D x : ℝ} (hK : 0 < K) (hD : 0 < D) (hx : 0 < x) :
    dampingExponent ν s t (K / D) / x = ν * t * exp (2 * s * log K - (2 * s * log D + log x)) := by
  rw [dampingExponent, rpow_def_of_pos (div_pos hK hD), log_div hK.ne' hD.ne', sub_add_eq_sub_sub,
    exp_sub, exp_log hx]
  ring_nf

/-- **At the scales (5.3) the damping exponent outgrows the scale parameter, for every positive
order.** For `ν, s, t > 0` the damping exponent `ν t K_j^{2s}` of the wavenumber `K_j = k_j/ℓ_j`
of packet `j` over the time `t`, divided by the scale parameter `x_{j-1}` of the stage, tends to
infinity. The construction bounds the amplification of this packet from below by
`e^{x_{j-1}/8}`, up to powers of the other scales; an upper bound of the form `e^{B x_{j-1}}` is
not a theorem of the library, and `tendsto_dampingExponent_sub_growth` compares the damping with
the upper bound `e^{G h_j}` that a bound for the gradient of the parent gives. The first stage
is `J ≥ 1` and the base scale `X > 0`: a family of scales that contains the scales of the Lean
construction.

Why it matters: over any fixed time the damping exponent of the mode of a late packet exceeds
every fixed multiple of the scale parameter, the quantity in which the construction measures
the amplification of the packet. It is a statement about numbers, not about a solution.
Proof idea: `log K_j ≥ x_{j-1}/j²`, and `log x_{j-1}` is small against `x_{j-1}/j²`
(`isLittleO_log_scale`). So the logarithm of the quotient tends to infinity
(`tendsto_mul_sub_atTop_of_isLittleO`). -/
@[answers unforced : family]
theorem tendsto_dampingExponent_div_scale (hJ : 1 ≤ J) (hX : 0 < X) {ν s t : ℝ} (hν : 0 < ν)
    (hs : 0 < s) (ht : 0 < t) :
    Tendsto (fun n ↦ dampingExponent ν s t (wavenumber J X n) / scaleSequence J X n)
      atTop atTop := by
  have h := tendsto_mul_sub_atTop_of_isLittleO (σ := 2 * s) (by positivity)
    (tendsto_logFrequency hJ hX)
    (Eventually.of_forall (logFrequency_le_log_wavenumber hJ hX))
    (isLittleO_log_scale hJ hX)
  refine ((tendsto_exp_atTop.comp h).const_mul_atTop (mul_pos hν ht)).congr fun n ↦ ?_
  have hd := dampingExponent_div ν s t (wavenumber_pos J X n) one_pos
    (scaleSequence_pos hJ hX n)
  simp only [div_one, log_one, mul_zero, zero_add] at hd
  simp only [Function.comp_apply, hd]

/-- For every `B`, the multiple `B x_{j-1}` of the scale parameter minus the damping exponent
`ν t K_j^{2s}` tends to `-∞`: from some stage on the linear damping factor of the wavenumber
`K_j` over the time `t` is below `e^{-B x_{j-1}}`. Here `J ≥ 1`, `X > 0` and `ν, s, t > 0`.

Why it matters: it is the first limit in the form of a difference of exponents: the linear
damping of the mode beats every factor `e^{B x_{j-1}}`. It is a statement about numbers.
Proof idea: `tendsto_dampingExponent_div_scale`. The quotient minus `B` tends to infinity, and
the scale parameter is at least `X > 0`. -/
@[answers unforced : family]
theorem tendsto_scale_sub_dampingExponent (hJ : 1 ≤ J) (hX : 0 < X) {ν s t : ℝ} (hν : 0 < ν)
    (hs : 0 < s) (ht : 0 < t) (B : ℝ) :
    Tendsto (fun n ↦ B * scaleSequence J X n -
      dampingExponent ν s t (wavenumber J X n)) atTop atBot := by
  have h := tendsto_dampingExponent_div_scale hJ hX hν hs ht
  have hpos : Tendsto (fun n ↦ X * (dampingExponent ν s t (wavenumber J X n) /
      scaleSequence J X n - B)) atTop atTop :=
    (tendsto_atTop_add_const_right atTop (-B) h).const_mul_atTop hX
  have hge : Tendsto (fun n ↦ dampingExponent ν s t (wavenumber J X n) -
      B * scaleSequence J X n) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ hpos
    filter_upwards [h.eventually_ge_atTop B] with n hn
    have hx := scaleSequence_pos hJ hX n
    have hxX := le_scaleSequence J hJ X hX.le n
    have he : dampingExponent ν s t (wavenumber J X n) - B * scaleSequence J X n =
        scaleSequence J X n * (dampingExponent ν s t (wavenumber J X n) /
          scaleSequence J X n - B) := by field_simp
    rw [he]
    exact mul_le_mul_of_nonneg_right hxX (by linarith)
  refine (tendsto_neg_atTop_atBot.comp hge).congr fun n ↦ ?_
  simp only [Function.comp_apply, neg_sub]

/-- **The damping exponent against the shear of the parent times the scale parameter.** For
`ν, s, t > 0` and every real `C`, the damping exponent of the wavenumber `K_{j+1} / k_j^C` over
the time `t`, divided by the product `h_j x_j` of the shear of the parent and the scale
parameter of the stage `j + 1`, tends to infinity. Here `k_j` is the frequency of the parent
packet, `J ≥ 1` and `X > 0`.

Why it matters: it is the general form of the limits of this file for the stage `j + 1`. The
limit survives the loss of any fixed power of the parent frequency and the division by the
shear of the parent. To apply it to the wavenumber `K |m|` of a packet a lower bound
`|m| ≥ k_j^{-C}` for the transported normal is needed; that bound is not proved here.
Proof idea: the logarithms of `k_j^C`, of `h_j` and of `x_j` are small against the logarithm
`x_j/(j + 1)²` of the frequency `k_{j+1}` (`isLittleO_log_frequency_succ`, `isLittleO_log_scale`),
and `log K_{j+1} ≥ log k_{j+1}`. -/
@[answers unforced : family]
theorem tendsto_dampingExponent_div_shear_mul_scale (hJ : 1 ≤ J) (hX : 0 < X) {ν s t : ℝ}
    (hν : 0 < ν) (hs : 0 < s) (ht : 0 < t) (C : ℝ) :
    Tendsto (fun n ↦ dampingExponent ν s t
      (wavenumber J X (n + 1) / frequency J X n ^ C) /
        (shear J X n * scaleSequence J X (n + 1))) atTop atTop := by
  have hk (n : ℕ) : 0 < frequency J X n := exp_pos _
  have hsh (n : ℕ) : 0 < shear J X n := exp_pos _
  -- the logarithm of the shear `h_j` is small against the logarithm of the next frequency
  have hlogsh : (fun n ↦ log (shear J X n)) =o[atTop] fun n ↦ logFrequency J X (n + 1) := by
    refine Asymptotics.IsBigO.trans_isLittleO ?_ (isLittleO_log_frequency_succ (X := X) hJ)
    refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun n ↦ ?_)
    have hj := stage_pos hJ n
    have h1 : (1 : ℝ) ≤ ((J + n : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ J + n by omega)
    have hx := scaleSequence_pos hJ hX n
    simp only [shear, frequency, log_exp, one_mul]
    rw [norm_of_nonneg (by positivity), norm_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_left hx.le (by positivity) (pow_le_pow_right₀ h1 (by norm_num))
  -- so are the logarithms of the power `k_j^C` of the parent frequency and of `h_j x_j`
  have hlog : (fun n ↦ 2 * s * log (frequency J X n ^ C) +
      log (shear J X n * scaleSequence J X (n + 1))) =o[atTop]
        fun n ↦ logFrequency J X (n + 1) := by
    have h1 : (fun n ↦ 2 * s * log (frequency J X n ^ C)) =o[atTop]
        fun n ↦ logFrequency J X (n + 1) := by
      have h := (isLittleO_log_frequency_succ (X := X) hJ).const_mul_left (2 * s * C)
      refine h.congr_left fun n ↦ ?_
      rw [log_rpow (hk n)]
      ring
    have h2 : (fun n ↦ log (shear J X n * scaleSequence J X (n + 1))) =o[atTop]
        fun n ↦ logFrequency J X (n + 1) := by
      have h := hlogsh.add ((isLittleO_log_scale hJ hX).comp_tendsto (tendsto_add_atTop_nat 1))
      refine h.congr_left fun n ↦ ?_
      simp only [Function.comp_apply]
      rw [log_mul (hsh n).ne' (scaleSequence_pos hJ hX (n + 1)).ne']
    exact h1.add h2
  -- hence `2s log K_{j+1}` minus these logarithms tends to infinity, and so does its exponential
  have h := tendsto_mul_sub_atTop_of_isLittleO (σ := 2 * s) (by positivity)
    ((tendsto_logFrequency hJ hX).comp (tendsto_add_atTop_nat 1))
    (Eventually.of_forall fun n ↦ logFrequency_le_log_wavenumber hJ hX (n + 1)) hlog
  refine ((tendsto_exp_atTop.comp h).const_mul_atTop (mul_pos hν ht)).congr fun n ↦ ?_
  simp only [Function.comp_apply]
  rw [dampingExponent_div ν s t (wavenumber_pos J X (n + 1)) (rpow_pos_of_pos (hk n) C)
    (mul_pos (hsh n) (scaleSequence_pos hJ hX (n + 1)))]

/-- **The limit survives every fixed power of the parent frequency.** For `ν, s, t > 0` and every
real exponent `C`, the damping exponent of the wavenumber `K_{j+1} / k_j^C` over the time `t`,
divided by the scale parameter `x_j` of the stage `j + 1`, tends to infinity. Here `k_j` is the
frequency of the parent packet. To apply this to the wavenumber `K_{j+1} |m|` of the packet one
needs a lower bound `|m| ≥ k_j^{-C}` for the transported normal.

Why it matters: the loss of a fixed power of the frequency of the parent packet does not
change the first limit (`tendsto_dampingExponent_div_scale`).
Proof idea: `tendsto_dampingExponent_div_shear_mul_scale`, and the shear is at least one
(`one_le_shear`). -/
theorem tendsto_dampingExponent_div_scale_of_loss (hJ : 1 ≤ J) (hX : 0 < X) {ν s t : ℝ}
    (hν : 0 < ν) (hs : 0 < s) (ht : 0 < t) (C : ℝ) :
    Tendsto (fun n ↦ dampingExponent ν s t
      (wavenumber J X (n + 1) / frequency J X n ^ C) / scaleSequence J X (n + 1))
      atTop atTop := by
  refine tendsto_atTop_mono (fun n ↦ ?_)
    (tendsto_dampingExponent_div_shear_mul_scale hJ hX hν hs ht C)
  have hx := scaleSequence_pos hJ hX (n + 1)
  exact div_le_div_of_nonneg_left (dampingExponent_nonneg hν.le ht.le s
    (div_nonneg (wavenumber_pos J X (n + 1)).le
      (rpow_nonneg (show 0 < frequency J X n from exp_pos _).le C))) hx
    (le_mul_of_one_le_left hx.le (one_le_shear hJ hX n))

/-- **The damping exponent against the shear of the parent.** For `X ≥ 1`, `ν, s, t > 0` and all
real `C`, `G`, `B`: the damping exponent of the wavenumber `K_{j+1} / k_j^C` over the time `t`,
minus `G h_j`, minus `B x_j`, tends to infinity. A parent whose gradient is at most `G h_j` gives
the amplitude of a packet a growth exponent at most `G h_j` in a time at most one
(`IsDampedAmplitude.norm_le`). Here `J ≥ 1`.

Why it matters: with that growth bound it gives `eventually_amplitude_le` of
`NavierStokes/Hypo/Amplitude.lean`: in the leading amplitude equation the damping of a late
packet exceeds every growth that a parent with a gradient of the size of its shear can give.
It is a statement about numbers.
Proof idea: `h_j ≥ 1` and `x_j ≥ 1`, so `G h_j + B x_j ≤ (|G| + |B|) h_j x_j`, and the quotient
of the damping exponent by `h_j x_j` tends to infinity
(`tendsto_dampingExponent_div_shear_mul_scale`). -/
@[answers unforced : family]
theorem tendsto_dampingExponent_sub_growth (hJ : 1 ≤ J) (hX : 1 ≤ X) {ν s t : ℝ} (hν : 0 < ν)
    (hs : 0 < s) (ht : 0 < t) (C G B : ℝ) :
    Tendsto (fun n ↦ dampingExponent ν s t
      (wavenumber J X (n + 1) / frequency J X n ^ C) - G * shear J X n -
        B * scaleSequence J X (n + 1)) atTop atTop := by
  have hX0 : 0 < X := zero_lt_one.trans_le hX
  have h := tendsto_dampingExponent_div_shear_mul_scale hJ hX0 hν hs ht C
  have hpos := tendsto_atTop_add_const_right atTop (-(|G| + |B|)) h
  refine tendsto_atTop_mono' atTop ?_ hpos
  filter_upwards [h.eventually_ge_atTop (|G| + |B|)] with n hn
  have hsh : 1 ≤ shear J X n := one_le_shear hJ hX0 n
  have hx : 1 ≤ scaleSequence J X (n + 1) := (le_scaleSequence J hJ X hX0.le (n + 1)).trans' hX
  set D := dampingExponent ν s t (wavenumber J X (n + 1) / frequency J X n ^ C) with hD
  set P := shear J X n * scaleSequence J X (n + 1) with hP
  have hP1 : 1 ≤ P := one_le_mul_of_one_le_of_one_le hsh hx
  have hDP : D = P * (D / P) := by field_simp
  have hG : G * shear J X n ≤ |G| * P :=
    (mul_le_mul_of_nonneg_right (le_abs_self G) (by linarith)).trans
      (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by linarith) hx) (abs_nonneg G))
  have hB : B * scaleSequence J X (n + 1) ≤ |B| * P :=
    (mul_le_mul_of_nonneg_right (le_abs_self B) (by linarith)).trans
      (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by linarith) hsh) (abs_nonneg B))
  have hfac : D / P - (|G| + |B|) ≤ P * (D / P - (|G| + |B|)) :=
    le_mul_of_one_le_left (by linarith) hP1
  rw [hDP] at *
  nlinarith

/-- **The damping rate against the square root of the shear.** For `ν, s > 0` the number
`ν K_{j+1}^{2s}`, the damping rate of a mode of the wavenumber of the packet `j + 1`, divided by
`√h_j` for the shear `h_j` of its parent, tends to infinity. In the construction the amplitude of
the packet grows at a rate of the order `√h_j` (the scaled time of Proposition 4.1); this theorem
compares the two numbers and proves nothing about that growth. Here `J ≥ 1` and `X > 0`.

Why it matters: for the scales (5.3) the frequency exceeds every power of the shear. This is
the situation of Remark 3.2 of Santibáñez-Leal (see the references of the module docstring).
Proof idea: `tendsto_dampingExponent_div_shear_mul_scale` with `t = 1` and `C = 0`, and
`√h_j ≤ h_j ≤ h_j x_j` from some stage on. -/
theorem tendsto_dampingRate_div_sqrt_shear (hJ : 1 ≤ J) (hX : 0 < X) {ν s : ℝ} (hν : 0 < ν)
    (hs : 0 < s) :
    Tendsto (fun n ↦ ν * wavenumber J X (n + 1) ^ (2 * s) / √(shear J X n))
      atTop atTop := by
  have hx1 : ∀ᶠ n in atTop, 1 ≤ scaleSequence J X (n + 1) := by
    have h0 := tendsto_scaleSequence_div_pow (X := X) hJ hX 0
    simp only [pow_zero, div_one] at h0
    exact (h0.comp (tendsto_add_atTop_nat 1)).eventually_ge_atTop 1
  refine tendsto_atTop_mono' atTop ?_
    (tendsto_dampingExponent_div_shear_mul_scale hJ hX hν hs one_pos 0)
  filter_upwards [hx1] with n hn
  have hsh := one_le_shear hJ hX n
  simp only [dampingExponent, rpow_zero, div_one, mul_one]
  refine div_le_div_of_nonneg_left
    (mul_nonneg hν.le (rpow_nonneg (wavenumber_pos J X (n + 1)).le _))
    (sqrt_pos.mpr (by linarith)) ?_
  calc √(shear J X n) ≤ shear J X n := sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
    _ ≤ shear J X n * scaleSequence J X (n + 1) := le_mul_of_one_le_right (by linarith) hn

/-- **The wavelength against the time width of the next stage.** For `X ≥ 1` and every natural
number `p`, the product `K_j W_{j+1}^p` of the wavenumber of packet `j` and the `p`-th power of
the time width `W_{j+1} = 3 x_{j+1} x_j / √h_j` of the next stage tends to infinity: the
wavelength of the packet is eventually below every such power of that time width. The horizon
of the stage `j` is `t_j + 2 W_{j+1}`. Here `J ≥ 1`.

Why it matters: it compares the spatial scale of a packet with the time scale of the next
stage, two of the scales that a computation of the construction would have to resolve
(question `zoom`). It is arithmetic on the scale sequences, not a statement about a
computation or about a solution.
Proof idea: `W_{j+1} ≥ h_j^{-1/2}` for `X ≥ 1`, and `(p/2) log h_j` is small against `log K_j`
(`isLittleO_log_shear`). -/
@[answers unforced zoom : family]
theorem tendsto_wavenumber_mul_timeWidth_pow (hJ : 1 ≤ J) (hX : 1 ≤ X) (p : ℕ) :
    Tendsto (fun n ↦ wavenumber J X n * timeWidth J X (n + 1) ^ p) atTop atTop := by
  have hX0 : 0 < X := zero_lt_one.trans_le hX
  have hsf : (fun n ↦ (p : ℝ) * ((1 / 2 : ℝ) * log (shear J X n))) =o[atTop]
      logFrequency J X :=
    ((isLittleO_log_shear (X := X) hJ).const_mul_left _).const_mul_left _
  have h := tendsto_mul_sub_atTop_of_isLittleO (σ := 1) one_pos (tendsto_logFrequency hJ hX0)
    (Eventually.of_forall (logFrequency_le_log_wavenumber hJ hX0)) hsf
  refine tendsto_atTop_mono (fun n ↦ ?_) (tendsto_exp_atTop.comp h)
  have hK := wavenumber_pos J X n
  have hsh : 0 < shear J X n := exp_pos _
  have hx1 := (le_scaleSequence J hJ X hX0.le (n + 1)).trans' hX
  have hx2 := (le_scaleSequence J hJ X hX0.le (n + 1 + 1)).trans' hX
  have hw : (√(shear J X n))⁻¹ ≤ timeWidth J X (n + 1) := by
    rw [timeWidth, previousShear, div_eq_mul_inv]
    refine le_mul_of_one_le_left (inv_nonneg.mpr (sqrt_nonneg _)) ?_
    nlinarith
  have hpow : ((√(shear J X n))⁻¹) ^ p ≤ timeWidth J X (n + 1) ^ p :=
    pow_le_pow_left₀ (inv_nonneg.mpr (sqrt_nonneg _)) hw p
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hpow hK.le)
  simp only [Function.comp_apply]
  rw [one_mul, exp_sub, exp_log hK, sqrt_eq_rpow, ← rpow_neg hsh.le, ← rpow_natCast,
    ← rpow_mul hsh.le, rpow_def_of_pos hsh, div_eq_mul_inv, ← exp_neg]
  ring_nf

/-! ### Powers of the logarithm of the wavenumber -/

/-- `log K_j / x_{j-1} → 0`: a multiple of the logarithm of the wavenumber is negligible against
the scale parameter. -/
theorem tendsto_log_wavenumber_div_scale (hJ : 1 ≤ J) (hX : 0 < X) :
    Tendsto (fun n ↦ log (wavenumber J X n) / scaleSequence J X n) atTop (𝓝 0) := by
  have h2 := tendsto_stage_inv_pow J (A := 2) (by norm_num)
  have hb : Tendsto (fun n : ℕ ↦ 2 * (((J + n : ℕ) : ℝ) ^ 2)⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero] using h2.const_mul 2
  refine squeeze_zero (fun n ↦ ?_) (fun n ↦ ?_) hb
  · exact div_nonneg ((logFrequency_pos hJ hX n).le.trans
      (logFrequency_le_log_wavenumber hJ hX n)) (scaleSequence_pos hJ hX n).le
  · have hx := scaleSequence_pos hJ hX n
    have hj := stage_pos hJ n
    have h1 : (1 : ℝ) ≤ ((J + n : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ J + n by omega)
    have hpow : ((J + n : ℕ) : ℝ) ^ (2 : ℝ) ≤ ((J + n : ℕ) : ℝ) ^ (7 / 2 : ℝ) :=
      rpow_le_rpow_of_exponent_le h1 (by norm_num)
    rw [rpow_two] at hpow
    rw [log_wavenumber, logFrequency, div_le_iff₀ hx]
    have h72 : scaleSequence J X n / ((J + n : ℕ) : ℝ) ^ (7 / 2 : ℝ) ≤
        scaleSequence J X n / ((J + n : ℕ) : ℝ) ^ 2 :=
      div_le_div_of_nonneg_left hx.le (pow_pos hj 2) hpow
    have he : 2 * (((J + n : ℕ) : ℝ) ^ 2)⁻¹ * scaleSequence J X n =
        scaleSequence J X n / ((J + n : ℕ) : ℝ) ^ 2 +
          scaleSequence J X n / ((J + n : ℕ) : ℝ) ^ 2 := by ring
    rw [he]
    exact add_le_add le_rfl h72

/-- The logarithm of the wavenumber tends to infinity. -/
theorem tendsto_log_wavenumber (hJ : 1 ≤ J) (hX : 0 < X) :
    Tendsto (fun n ↦ log (wavenumber J X n)) atTop atTop :=
  tendsto_atTop_mono (logFrequency_le_log_wavenumber hJ hX) (tendsto_logFrequency hJ hX)

/-- `(log K_j)^γ / x_{j-1} → 0` for every fixed `γ ≤ 1`, at the scales (5.3) with `J ≥ 1` and
`X > 0`.

Why it matters: a damping exponent that is a fixed power `γ ≤ 1` of `log K` is negligible
against the scale parameter, unlike every positive power of `K`
(`tendsto_dampingExponent_div_scale`). It is a statement about numbers: it does not show that
a logarithmic dissipation preserves the construction.
Proof idea: `(log K_j)^γ ≤ log K_j` once `log K_j ≥ 1`, and `log K_j / x_{j-1} → 0`
(`tendsto_log_wavenumber_div_scale`). -/
@[answers unforced : family]
theorem tendsto_log_rpow_div_scale (hJ : 1 ≤ J) (hX : 0 < X) {γ : ℝ} (hγ : γ ≤ 1) :
    Tendsto (fun n ↦ log (wavenumber J X n) ^ γ / scaleSequence J X n) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun n ↦ ?_) ?_
    (tendsto_log_wavenumber_div_scale hJ hX)
  · exact div_nonneg (rpow_nonneg ((logFrequency_pos hJ hX n).le.trans
      (logFrequency_le_log_wavenumber hJ hX n)) γ) (scaleSequence_pos hJ hX n).le
  · filter_upwards [(tendsto_log_wavenumber hJ hX).eventually_ge_atTop 1] with n hn
    have h := rpow_le_rpow_of_exponent_le hn hγ
    rw [rpow_one] at h
    exact div_le_div_of_nonneg_right h (scaleSequence_pos hJ hX n).le

/-- `(log K_j)^γ / x_{j-1} → ∞` for every `γ > 1`: a power above one of the logarithm of the
wavenumber exceeds every multiple of the scale parameter. Here `J ≥ 1` and `X > 0`.

Why it matters: with `tendsto_log_rpow_div_scale` it shows that `γ = 1` is the border for the
powers of `log K_j` against the scale parameter.
Proof idea: for a natural number `A` with `A (γ - 1) > 3`, `log K_j ≥ x_{j-1}/j² ≥ j^A` from
some stage on. So `(log K_j)^{γ-1} ≥ j³` and `(log K_j)^γ ≥ j³ · x_{j-1}/j² = j x_{j-1}`. -/
theorem tendsto_log_rpow_div_scale_atTop (hJ : 1 ≤ J) (hX : 0 < X) {γ : ℝ} (hγ : 1 < γ) :
    Tendsto (fun n ↦ log (wavenumber J X n) ^ γ / scaleSequence J X n) atTop atTop := by
  obtain ⟨A, hA⟩ := exists_nat_gt (3 / (γ - 1))
  have hγ0 : 0 < γ - 1 := by linarith
  have hlim := tendsto_scaleSequence_div_pow (X := X) hJ hX (A + 2)
  have hstage : Tendsto (fun n : ℕ ↦ ((J + n : ℕ) : ℝ)) atTop atTop := by
    have h := tendsto_natCast_atTop_atTop (R := ℝ)
    exact h.comp (tendsto_atTop_mono (fun n ↦ Nat.le_add_left n J) tendsto_id)
  refine tendsto_atTop_mono' atTop ?_ hstage
  filter_upwards [hlim.eventually_ge_atTop 1] with n hn
  have hx := scaleSequence_pos hJ hX n
  have hj := stage_pos hJ n
  have h1 : (1 : ℝ) ≤ ((J + n : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ J + n by omega)
  -- `x/j² ≥ j^A`
  have hL : ((J + n : ℕ) : ℝ) ^ A ≤ logFrequency J X n := by
    rw [logFrequency, le_div_iff₀ (pow_pos hj 2), ← pow_add]
    simpa only [one_mul] using (le_div_iff₀ (pow_pos hj (A + 2))).mp hn
  have hLK := hL.trans (logFrequency_le_log_wavenumber hJ hX n)
  have hK0 : 0 ≤ log (wavenumber J X n) := (pow_nonneg hj.le A).trans hLK
  have hLpos := logFrequency_pos hJ hX n
  rw [le_div_iff₀ hx]
  -- `(log K)^γ = (log K)^(γ-1) · log K ≥ j^(A(γ-1)) · x/j² ≥ j³ · x/j²`
  have hsplit : log (wavenumber J X n) ^ γ =
      log (wavenumber J X n) ^ (γ - 1) * log (wavenumber J X n) := by
    have hKpos : 0 < log (wavenumber J X n) :=
      hLpos.trans_le (logFrequency_le_log_wavenumber hJ hX n)
    rw [← rpow_add_one hKpos.ne']
    ring_nf
  have hfirst : ((J + n : ℕ) : ℝ) ^ (3 : ℝ) ≤ log (wavenumber J X n) ^ (γ - 1) := by
    calc ((J + n : ℕ) : ℝ) ^ (3 : ℝ) ≤ ((J + n : ℕ) : ℝ) ^ ((A : ℝ) * (γ - 1)) := by
          refine rpow_le_rpow_of_exponent_le h1 ?_
          have := (div_lt_iff₀ hγ0).mp hA
          linarith
      _ = (((J + n : ℕ) : ℝ) ^ A) ^ (γ - 1) := by
          rw [← rpow_natCast, ← rpow_mul hj.le]
      _ ≤ log (wavenumber J X n) ^ (γ - 1) :=
          rpow_le_rpow (pow_nonneg hj.le A) hLK hγ0.le
  have hsecond : scaleSequence J X n / ((J + n : ℕ) : ℝ) ^ 2 ≤ log (wavenumber J X n) :=
    logFrequency_le_log_wavenumber hJ hX n
  rw [hsplit]
  calc ((J + n : ℕ) : ℝ) * scaleSequence J X n
      = ((J + n : ℕ) : ℝ) ^ (3 : ℝ) * (scaleSequence J X n / ((J + n : ℕ) : ℝ) ^ 2) := by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, rpow_natCast]
        field_simp
    _ ≤ log (wavenumber J X n) ^ (γ - 1) * log (wavenumber J X n) :=
        mul_le_mul hfirst hsecond (by positivity) (rpow_nonneg hK0 _)

/-! ### The damping budget against the bound for the mean part of the initial increment -/

/-- **A damping budget and the present bound for the mean increment do not fit together.** Let
`x_n → ∞` be scale parameters, `k_n` frequencies that are positive from some stage on and `ℓ_n`
localization lengths, and let `a, s, B > 0`. Suppose that, from some stage on,

* `ℓ_n⁻¹ ≥ x_n^a` (the localization condition (4.5) of the paper,
  `e∗ Θ⁶⁰ ≤ x_prev⁻¹⁰` with `e∗ = C (ε Θ G∗² + E∗ + ℓ K_h^c/ε)`, `G∗ ≥ 1`, `K_h ≥ 2` and
  `Θ ≥ β^{-1/2} ≥ x_prev/√2`, gives `ℓ⁻¹ ≥ c x_prev¹⁴¹`, hence such a bound with `x = x_prev` and
  every `a < 141` at late stages; this is a reading of the paper, not a Lean statement), and
* `(k_n/ℓ_n)^{2s} ≤ B x_n` (the damping exponent of the packet is at most a fixed multiple of
  the scale parameter).

Then `k_n⁻² ℓ_n^{-m} → ∞` for every `m` with `a s (m + 2) > 1`. The paper bounds the `H^m` norm
of the mean part of the initial increment of a packet by `ℓ^{-m} k⁻²` times a power of the data
bound ((3.17)), with no exponentially small factor. So under such a damping budget for a
dissipation of order `2s > 0` that bound cannot give convergence of the initial data in `H^m`
for `m > 1/(a s) - 2`. This is a statement about the bound, not about the norm itself. For
`2 a s > 1` the two hypotheses already exclude frequencies `k_n ≥ 1` (`order_le_of_budget`, the
case `m = 0`); for such frequencies the statement has content in the range
`1/(m + 2) < a s ≤ 1/2`. The statement is for all sequences with these properties, not only
for the scales (5.3).

Why it matters: it shows where a damping budget meets the present estimates of the
construction: the factor of the bound for the mean part of the initial increment then grows
without bound. It does not say that the increments or the data diverge.
Proof idea: the budget gives `(k/ℓ)⁻² ≥ (B x)^{-1/s}`, and the localization gives
`ℓ^{-(m + 2)} ≥ x^{a (m + 2)}`. Their product is `k⁻² ℓ^{-m}`, and the exponent
`a (m + 2) - 1/s` of `x` is positive. -/
@[answers unforced : lemma]
theorem tendsto_mean_majorant_of_budget {x k ℓ : ℕ → ℝ} {a s B m : ℝ} (ha : 0 < a) (hs : 0 < s)
    (hB : 0 < B) (hx : Tendsto x atTop atTop) (hk : ∀ᶠ n in atTop, 0 < k n)
    (hloc : ∀ᶠ n in atTop, x n ^ a ≤ (ℓ n)⁻¹)
    (hbudget : ∀ᶠ n in atTop, (k n / ℓ n) ^ (2 * s) ≤ B * x n) (hm : 1 < a * s * (m + 2)) :
    Tendsto (fun n ↦ k n ^ (-2 : ℝ) * ℓ n ^ (-m)) atTop atTop := by
  have hℓ : ∀ᶠ n in atTop, 0 < ℓ n := by
    filter_upwards [hx.eventually_gt_atTop 0, hloc] with n hxn hlocn
    exact inv_pos.mp ((rpow_pos_of_pos hxn a).trans_le hlocn)
  have has : 0 < a * s := mul_pos ha hs
  have hm2 : 0 < m + 2 := by
    by_contra hneg
    have : a * s * (m + 2) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos has.le (not_lt.mp hneg)
    linarith
  have hexp : 0 < a * (m + 2) - 1 / s := by
    rw [sub_pos, div_lt_iff₀ hs]
    linarith
  have hlim : Tendsto (fun n ↦ B ^ (-(1 / s)) * x n ^ (a * (m + 2) - 1 / s)) atTop atTop :=
    ((tendsto_rpow_atTop hexp).comp hx).const_mul_atTop (rpow_pos_of_pos hB _)
  refine tendsto_atTop_mono' atTop ?_ hlim
  filter_upwards [hx.eventually_gt_atTop 0, hk, hℓ, hloc, hbudget] with n hxn hkn hℓn hlocn hbn
  have hBx : 0 < B * x n := mul_pos hB hxn
  have hK : 0 < k n / ℓ n := div_pos hkn hℓn
  -- `k/ℓ ≤ (B x)^{1/(2s)}`, hence `(B x)^{-1/s} ≤ (k/ℓ)⁻²`
  have h2 : k n / ℓ n ≤ (B * x n) ^ (1 / (2 * s)) := by
    have h := rpow_le_rpow (rpow_nonneg hK.le _) hbn
      (by positivity : (0 : ℝ) ≤ 1 / (2 * s))
    rwa [← rpow_mul hK.le, mul_one_div_cancel (by positivity), rpow_one] at h
  have h3 : (B * x n) ^ (-(1 / s)) ≤ (k n / ℓ n) ^ (-2 : ℝ) := by
    have h := rpow_le_rpow_of_nonpos hK h2 (by norm_num : (-2 : ℝ) ≤ 0)
    rwa [← rpow_mul hBx.le, show 1 / (2 * s) * (-2 : ℝ) = -(1 / s) by field_simp] at h
  -- `x^{a (m + 2)} ≤ ℓ^{-(m + 2)}`
  have h4 : x n ^ (a * (m + 2)) ≤ ℓ n ^ (-(m + 2)) := by
    have h := rpow_le_rpow (rpow_nonneg hxn.le a) hlocn hm2.le
    rwa [← rpow_mul hxn.le, inv_rpow hℓn.le, ← rpow_neg hℓn.le] at h
  have hsplit : k n ^ (-2 : ℝ) * ℓ n ^ (-m) = (k n / ℓ n) ^ (-2 : ℝ) * ℓ n ^ (-(m + 2)) := by
    have hℓ2 : ℓ n ^ (-2 : ℝ) ≠ 0 := (rpow_pos_of_pos hℓn _).ne'
    rw [div_rpow hkn.le hℓn.le, neg_add, rpow_add hℓn]
    field_simp
  rw [hsplit]
  calc B ^ (-(1 / s)) * x n ^ (a * (m + 2) - 1 / s)
      = (B * x n) ^ (-(1 / s)) * x n ^ (a * (m + 2)) := by
        rw [mul_rpow hB.le hxn.le, sub_eq_add_neg, rpow_add hxn]
        ring
    _ ≤ (k n / ℓ n) ^ (-2 : ℝ) * ℓ n ^ (-(m + 2)) :=
        mul_le_mul h3 h4 (rpow_nonneg hxn.le _) (rpow_nonneg hK.le _)

/-- **A damping budget and the localization bound the order.** Let `x_n → ∞` be scale
parameters, `k_n` frequencies and `ℓ_n` localization lengths, and let `a, s, B > 0`. Suppose
that, from some stage on, `k_n ≥ 1`, `ℓ_n⁻¹ ≥ x_n^a` and `(k_n/ℓ_n)^{2s} ≤ B x_n`. Then
`2 a s ≤ 1`. So for `2 a s > 1` no scales with frequencies at least one satisfy the localization
condition and the damping budget together; with the exponents `a < 141` that (4.5) of the paper
gives at late stages (a reading of the paper, see `tendsto_mean_majorant_of_budget`), this
concerns every `s > 1/282`. It is an incompatibility of two conditions on the scales, not a
statement about a solution, and `1/282` is not a threshold for the fluid equations. The
statement is for all sequences with these properties, not only for the scales (5.3).

Why it matters: it bounds the order of a dissipation whose damping of the packets could stay
within a fixed multiple of the scale parameter, for every choice of scales with such a
localization.
Proof idea: the case `m = 0` of `tendsto_mean_majorant_of_budget`. For `2 a s > 1` it gives
`k_n⁻² → ∞`, against `k_n ≥ 1`. -/
@[answers unforced : lemma]
theorem order_le_of_budget {x k ℓ : ℕ → ℝ} {a s B : ℝ} (ha : 0 < a) (hs : 0 < s) (hB : 0 < B)
    (hx : Tendsto x atTop atTop) (hk : ∀ᶠ n in atTop, 1 ≤ k n)
    (hloc : ∀ᶠ n in atTop, x n ^ a ≤ (ℓ n)⁻¹)
    (hbudget : ∀ᶠ n in atTop, (k n / ℓ n) ^ (2 * s) ≤ B * x n) : 2 * a * s ≤ 1 := by
  by_contra hcon
  have hm : 1 < a * s * ((0 : ℝ) + 2) := by linarith [not_le.mp hcon]
  have hlim := tendsto_mean_majorant_of_budget ha hs hB hx
    (hk.mono fun n hn ↦ zero_lt_one.trans_le hn) hloc hbudget hm
  obtain ⟨n, hn, hkn⟩ := ((hlim.eventually_gt_atTop 1).and hk).exists
  have hle : k n ^ (-2 : ℝ) * ℓ n ^ (-(0 : ℝ)) ≤ 1 := by
    rw [neg_zero, rpow_zero, mul_one]
    exact rpow_le_one_of_one_le_of_nonpos hkn (by norm_num)
  linarith

/-! ### The scales of the construction -/

open EulerPacketInduction in
/-- The first stage of the scales that the construction of level 6 selects is at least one.

Why it matters: it is the premise `J ≥ 1` of the limits of this file, for the selected scales.
Proof idea: the construction asks for `J ≥ 3`
(`Euler.PacketInductionScales.Scales.stage_large`). -/
theorem one_le_constructionScales_stage : 1 ≤ constructionScales.J :=
  le_trans (by norm_num) constructionScales.stage_large

open EulerPacketInduction in
/-- The base scale of the scales that the construction of level 6 selects is at least one.

Why it matters: it is the premise `X ≥ 1` of the limits of this file, for the selected scales.
Proof idea: the construction asks for `X ≥ 8`
(`Euler.PacketInductionScales.Scales.x_large`). -/
theorem one_le_constructionScales_base : (1 : ℝ) ≤ constructionScales.X :=
  le_trans (by norm_num) constructionScales.x_large

open EulerPacketInduction in
/-- The first limit for the scales that the construction of level 6 selects
(`EulerPacketInduction.constructionScales`): for `ν, s, t > 0` the damping exponent of the
wavenumber of the packet of stage `j = J + n` over the time `t`, divided by its scale parameter,
tends to infinity. The other limits of this file hold for these scales in the same way. One
example: the selected scales.

Why it matters: the scales that the Lean construction selects belong to the family of the
limits of this file, so the family has the instance that the construction uses.
Proof idea: `tendsto_dampingExponent_div_scale` with `one_le_constructionScales_stage` and
`one_le_constructionScales_base`. -/
@[answers unforced : construction]
theorem constructionScales_overdamped {ν s t : ℝ} (hν : 0 < ν) (hs : 0 < s) (ht : 0 < t) :
    Tendsto (fun n ↦ dampingExponent ν s t
        (wavenumber constructionScales.J constructionScales.X n) /
        scaleSequence constructionScales.J constructionScales.X n) atTop atTop :=
  tendsto_dampingExponent_div_scale one_le_constructionScales_stage
    (zero_lt_one.trans_le one_le_constructionScales_base) hν hs ht

end NavierStokes.Hypo
