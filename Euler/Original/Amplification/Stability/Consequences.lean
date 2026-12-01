/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Original.Amplification.Growth.Ideal
import PDE.Analysis.Scalar.ElementaryBounds

public import Euler.Original.Amplification.Stability.Relative
public import Euler.Original.Amplification.Frame.RaySystem
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Topology.Algebra.Module.ModuleTopology

/-!
# Pressure sign and frame numerators after the relative estimate

The conversions at the end of §4.5 and the start of §4.6 of the Euler paper. From the relative
error (4.28) and the lower bound `Vλ ≥ 0.625739 (1 + λ) V0` of (4.26),
`scalarODE_relative_state_consequences` derives `V > 0`, `V/Vλ = 1 + O(δ)` and
`U/V = rλ + O(δ)` with the constant `1000000/625739`. `pressure_ratio_error` turns an error
bound on the pressure numerator `J` into the estimate `J/V = P0 + β + Q0 rλ + O(e)` of
(4.29), and positivity of `J/V` is the sign condition (4.9) of Claim 1 of Proposition 4.1.
`scalarODE_ideal_numerator_positive` gives the sign of the ideal numerator along the flow.
`third_ratio_error` controls `w3 = W/V`, and `frame_cross_numerator_error` and
`frame_cross_error_from_matrix` bound the cross-product numerator of (4.30) against its ideal
value `-1 + βP0 + (1 + P0²) rλ² + P0 Q0 rλ`. SymLean's `cas` writes the error in `w3` as one
fraction.

## Main definitions

* `Euler.PacketFrameStability.rowAction`: a row of the normalized parent gradient applied to
  the velocity ratios.
* `Euler.PacketFrameStability.frameCrossNumerator`: the cross-product numerator of (4.30).
* `Euler.PacketFrameStability.idealCrossNumerator`: its ideal value.
* `Euler.PacketFrameStability.velocityDirectionNormSq`: the normalization `Ev` of (4.30).

## Main results

* `Euler.PacketFrameStability.scalarODE_primary_logderivative_bound`: `|V₁/V| ≤ 4` for
  `t ≥ 1`.
* `Euler.PacketFrameStability.scalarODE_relative_state_consequences`: positivity and relative
  control of `V` and `U/V`.
* `Euler.PacketFrameStability.pressure_ratio_error`: the estimate (4.29) for `J/V`.
* `Euler.PacketFrameStability.frame_cross_error_from_matrix`: the cross numerator of (4.30)
  from ray, state and matrix errors.
* `Euler.PacketFrameStability.velocity_direction_norm_bound`: `Ev - 1 ≤ 3681 ε² Θ^4`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Sections 4.5 and 4.6; Proposition 4.1.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 2 to 6.
-/

public section

noncomputable section

section

open Set

namespace Euler.PacketFrameStability

open Real Euler.PacketGrowth Euler.PacketRay

/-- Exact relation between the original and inverted logarithmic slopes. -/
theorem inverted_logarithmic_identity
    {ε y : ℝ} {V V₁ : ℝ → ℝ} (hε : ε ≠ 0) (hy : y ≠ 0)
    (hV : V (y⁻¹ / ε) ≠ 0) :
    y ^ 2 * (-ε * invertedScalarDeriv ε V V₁ y / invertedScalar ε V y) - ε * y =
      V₁ (y⁻¹ / ε) / V (y⁻¹ / ε) := by
  have halg (v w : ℝ) (hv : v ≠ 0) :
      y ^ 2 * (-ε * (-v / y ^ 2 - w / (ε * y ^ 3)) / (v / y)) - ε * y = w / v := by grind
  exact halg (V (y⁻¹ / ε)) (V₁ (y⁻¹ / ε)) hV

/-- The logarithmic slope is bounded uniformly in the initial nonnegative
slope after time one. -/
theorem scalarODE_primary_logderivative_bound
    {ε : ℝ} {V V₁ : ℝ → ℝ}
    (hε : 0 < ε) (hεsmall : ε ≤ 1 / 4)
    (hV : ∀ t, 0 ≤ t → HasDerivAt V (V₁ t) t)
    (hflux : ∀ t, 0 ≤ t →
      HasDerivAt (fun s ↦ (1 + (ε ^ 2 * s ^ 2) ^ 2) * V₁ s)
        (2 * (1 - ε ^ 2 * (ε ^ 2 * t ^ 2)) * V t) t)
    (hV0 : V 0 = 1) (hV₁0 : 0 ≤ V₁ 0) :
    ∀ t, 1 ≤ t → |V₁ t / V t| ≤ 4 := by
  intro t ht
  have htpos : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have hεne : ε ≠ 0 := ne_of_gt hε
  have hVp := scalarODE_global_positive hε hεsmall hV hflux hV0 hV₁0 t htpos.le
  by_cases hpre : t ≤ 1 / ε
  · have hT : 0 ≤ 1 / ε := by positivity
    have hscale : ε ^ 2 * (1 / ε) ^ 2 ≤ 1 := by field_simp; norm_num
    have hp := scalarODE_positive (sq_nonneg ε) (by nlinarith : ε ^ 2 ≤ 1 / 2)
      hT hscale (fun s hs ↦ hV s hs.1) (fun s hs ↦ hflux s hs.1) hV0 hV₁0 t ⟨htpos.le, hpre⟩
    have hu := scalarODE_log_derivative_upper (sq_nonneg ε) (by nlinarith : ε ^ 2 ≤ 1 / 2)
      hT hscale (fun s hs ↦ hV s hs.1) (fun s hs ↦ hflux s hs.1) hV0 hV₁0 t ⟨htpos, hpre⟩
    have hnonneg : 0 ≤ V₁ t / V t := div_nonneg hp.2 hVp.le
    rw [abs_of_nonneg hnonneg]
    have hinv : 1 / t ≤ 1 := (div_le_one htpos).mpr ht
    linarith
  · have hεt : 1 ≤ ε * t := by
      have hh := (div_le_iff₀ hε).mp (le_of_not_ge hpre)
      nlinarith only [hh]
    let y := 1 / (ε * t)
    have hy : 0 < y := by dsimp [y]; positivity
    have hy1 : y ≤ 1 := by dsimp [y]; exact (div_le_one (by positivity)).mpr hεt
    have harg : y⁻¹ / ε = t := by dsimp [y]; rw [one_div, inv_inv]; field_simp
    have hz := scalarODE_inverted_riccati_range hε hεsmall hV hflux hV0 hV₁0 y hy hy1
    have hid := inverted_logarithmic_identity (V₁ := V₁) hεne (ne_of_gt hy)
      (show V (y⁻¹ / ε) ≠ 0 by rw [harg]; exact ne_of_gt hVp)
    rw [harg] at hid
    let z := -ε * invertedScalarDeriv ε V V₁ y / invertedScalar ε V y
    have hz0 : 0 ≤ z := hz.1
    have hz4 : z ≤ 4 := hz.2
    have hy2 : y ^ 2 ≤ 1 := by nlinarith only [hy.le, hy1]
    have hmul := mul_le_mul_of_nonneg_left hz4 (sq_nonneg y)
    have hepsy : 0 ≤ ε * y := mul_nonneg hε.le hy.le
    have hepsyUpper : ε * y ≤ 1 := by nlinarith only [hε, hεsmall, hy.le, hy1]
    have hzmul : 0 ≤ y ^ 2 * z := mul_nonneg (sq_nonneg y) hz0
    apply abs_le.mpr
    dsimp [z] at hmul hzmul
    constructor <;> nlinarith only [hid, hmul, hepsy, hepsyUpper, hzmul, hy2]

/-- The ideal pressure numerator has the sign required for the next-frame
construction, throughout the forward evolution. -/
theorem scalarODE_ideal_numerator_positive
    {ε : ℝ} {V V₁ : ℝ → ℝ}
    (hε : 0 < ε) (hεsmall : ε ≤ 1 / 4)
    (hV : ∀ t, 0 ≤ t → HasDerivAt V (V₁ t) t)
    (hflux : ∀ t, 0 ≤ t →
      HasDerivAt (fun s ↦ (1 + (ε ^ 2 * s ^ 2) ^ 2) * V₁ s)
        (2 * (1 - ε ^ 2 * (ε ^ 2 * t ^ 2)) * V t) t)
    (hV0 : V 0 = 1) (hV₁0 : 0 ≤ V₁ 0) :
    ∀ t, 0 ≤ t → ε ^ 2 * V t ≤
      (ε ^ 2 * t ^ 2 + ε ^ 2) * V t + 2 * ε ^ 2 * t * V₁ t := by
  intro t ht
  have hVp := scalarODE_global_positive hε hεsmall hV hflux hV0 hV₁0 t ht
  have hεne : ε ≠ 0 := ne_of_gt hε
  by_cases hpre : t ≤ 1 / ε
  · have hT : 0 ≤ 1 / ε := by positivity
    have hscale : ε ^ 2 * (1 / ε) ^ 2 ≤ 1 := by field_simp; norm_num
    have hp := scalarODE_positive (sq_nonneg ε) (by nlinarith : ε ^ 2 ≤ 1 / 2)
      hT hscale (fun s hs ↦ hV s hs.1) (fun s hs ↦ hflux s hs.1) hV0 hV₁0 t ⟨ht, hpre⟩
    have h₁ := mul_nonneg (mul_nonneg (sq_nonneg ε) (sq_nonneg t)) hVp.le
    have h₂ := mul_nonneg (mul_nonneg (by positivity : 0 ≤ 2 * ε ^ 2) ht) hp.2
    nlinarith only [h₁, h₂]
  · have hpost : 1 / ε ≤ t := le_of_not_ge hpre
    have hposit :=
      scalarODE_post_inversion_positive_derivative hε hεsmall hV hflux hV0 hV₁0 t hpost
    have hεt : 1 ≤ ε * t := by
      have hh := (div_le_iff₀ hε).mp hpost
      nlinarith only [hh]
    have hεt2 : 1 ≤ ε ^ 2 * t ^ 2 := by nlinarith only [hεt]
    have hε2 : 2 * ε ^ 2 ≤ 1 := by nlinarith only [hε, hεsmall]
    have h₁ := mul_nonneg (show 0 ≤ ε ^ 2 * t ^ 2 - 2 * ε ^ 2 by linarith) hVp.le
    have h₂ := mul_nonneg (by positivity : 0 ≤ 2 * ε ^ 2) hposit.le
    nlinarith only [h₁, h₂]

/-- Relative control of both components gives positivity and control of
the logarithmic ratio without dividing by an uncontrolled quantity. -/
private theorem relative_state_error_consequences
    {U V Z Z₁ η : ℝ} (hZ : 0 < Z) (hη : 0 ≤ η) (hηsmall : η ≤ 1 / 2)
    (herror : |V - Z| + |U + Z₁| ≤ η * Z) (hslope : |Z₁ / Z| ≤ 4) :
    0 < V ∧ |V / Z - 1| ≤ η ∧ |U / V + Z₁ / Z| ≤ 10 * η := by
  have hVerror : |V - Z| ≤ η * Z := by linarith [abs_nonneg (U + Z₁)]
  have hUerror : |U + Z₁| ≤ η * Z := by linarith [abs_nonneg (V - Z)]
  have hVlower : Z / 2 ≤ V := by
    have hh := (abs_le.mp hVerror).1
    have hm := mul_le_mul_of_nonneg_right hηsmall hZ.le
    nlinarith only [hh, hm]
  have hVp : 0 < V := by linarith only [hZ, hVlower]
  have hZne : Z ≠ 0 := ne_of_gt hZ
  have hVne : V ≠ 0 := ne_of_gt hVp
  have hZ₁abs : |Z₁| ≤ 4 * Z := by
    rw [abs_div, abs_of_pos hZ, div_le_iff₀ hZ] at hslope
    exact hslope
  refine ⟨hVp, ?_, ?_⟩
  · have hid : V / Z - 1 = (V - Z) / Z := by field_simp
    rw [hid, abs_div, abs_of_pos hZ, div_le_iff₀ hZ]
    exact hVerror
  · have hnum : |U * Z + Z₁ * V| ≤ 5 * η * Z ^ 2 := by
      have h₁ := mul_le_mul_of_nonneg_right hUerror hZ.le
      have h₂ := mul_le_mul hZ₁abs hVerror (abs_nonneg _) (by positivity : 0 ≤ 4 * Z)
      have ht := abs_add_le ((U + Z₁) * Z) (Z₁ * (V - Z))
      rw [abs_mul, abs_mul, abs_of_pos hZ] at ht
      have hid : (U + Z₁) * Z + Z₁ * (V - Z) = U * Z + Z₁ * V := by ring
      rw [hid] at ht
      nlinarith only [ht, h₁, h₂]
    have hid : U / V + Z₁ / Z = (U * Z + Z₁ * V) / (V * Z) := by field_simp
    rw [hid, abs_div, abs_of_pos (mul_pos hVp hZ), div_le_iff₀ (mul_pos hVp hZ)]
    have hm := mul_le_mul_of_nonneg_right hVlower (by positivity : 0 ≤ 10 * η * Z)
    nlinarith only [hnum, hm]

/-- The rational primary-solution comparison gives relative stability uniformly
in the nonnegative initial slope. -/
theorem scalarODE_relative_state_consequences
    {ε lam δ t U V : ℝ} {F F₁ Z Z₁ : ℝ → ℝ}
    (hε : 0 < ε) (hεsmall : ε ≤ 1 / 4) (hlam : 0 ≤ lam) (ht : 1 ≤ t)
    (hδ : 0 ≤ δ) (hsmall : 2 * (1000000 / 625739) * δ ≤ 1)
    (hF : ∀ t, 0 ≤ t → HasDerivAt F (F₁ t) t)
    (hZ : ∀ t, 0 ≤ t → HasDerivAt Z (Z₁ t) t)
    (hfluxF : ∀ t, 0 ≤ t →
      HasDerivAt (fun s ↦ (1 + (ε ^ 2 * s ^ 2) ^ 2) * F₁ s)
        (2 * (1 - ε ^ 2 * (ε ^ 2 * t ^ 2)) * F t) t)
    (hfluxZ : ∀ t, 0 ≤ t →
      HasDerivAt (fun s ↦ (1 + (ε ^ 2 * s ^ 2) ^ 2) * Z₁ s)
        (2 * (1 - ε ^ 2 * (ε ^ 2 * t ^ 2)) * Z t) t)
    (hF0 : F 0 = 1) (hF₁0 : F₁ 0 = 0) (hZ0 : Z 0 = 1) (hZ₁0 : Z₁ 0 = lam)
    (herror : |V - Z t| + |U + Z₁ t| ≤ δ * (1 + lam) * F t) :
    0 < V ∧ |V / Z t - 1| ≤ (1000000 / 625739) * δ ∧
      |U / V + Z₁ t / Z t| ≤ 10 * ((1000000 / 625739) * δ) := by
  have hZ₁0pos : 0 ≤ Z₁ 0 := by rw [hZ₁0]; exact hlam
  have hZpos := scalarODE_global_positive hε hεsmall hZ hfluxZ hZ0 hZ₁0pos t
    (zero_le_one.trans ht)
  have hcompare := scalarODE_slope_uniform_lower_rational hε hεsmall hlam hF hZ hfluxF hfluxZ
    hF0 hF₁0 hZ0 hZ₁0 t ht
  have hlower : ((625739 / 1000000) * (1 + lam)) * F t ≤ Z t := by linarith
  have hslope := scalarODE_primary_logderivative_bound hε hεsmall hZ hfluxZ hZ0 hZ₁0pos t ht
  have hη : 0 ≤ (1000000 / 625739 : ℝ) * δ := mul_nonneg (by norm_num) hδ
  have hηsmall : (1000000 / 625739) * δ ≤ 1 / 2 := by linarith only [hsmall]
  have hrelative : |V - Z t| + |U + Z₁ t| ≤ ((1000000 / 625739) * δ) * Z t := by nlinarith
  exact relative_state_error_consequences hZpos hη hηsmall hrelative hslope

/-- Division of the pressure-numerator error is safe once positivity and
the logarithmic-ratio bounds have been derived. -/
theorem pressure_ratio_error
    {Θ η j P₀ Q₀ β U V r₀ J : ℝ}
    (hΘ : 1 ≤ Θ) (hηsmall : η ≤ 1 / 2) (hj : 0 ≤ j)
    (hV : 0 < V) (hQ₀ : |Q₀| ≤ 2 * Θ ^ 2) (hr₀ : |r₀| ≤ 4)
    (hr : |U / V - r₀| ≤ 10 * η)
    (hJ : |J - ((P₀ + β) * V + Q₀ * U)| ≤ j * (|U| + |V|)) :
    |J / V - (P₀ + β + Q₀ * r₀)| ≤ 10 * j + 20 * Θ ^ 2 * η := by
  have hVne : V ≠ 0 := ne_of_gt hV
  have hrabs : |U / V| ≤ 9 := by grind
  have hUabs : |U| ≤ 9 * V := by
    rw [abs_div, abs_of_pos hV, div_le_iff₀ hV] at hrabs
    exact hrabs
  have hJdiv : |(J - ((P₀ + β) * V + Q₀ * U)) / V| ≤ 10 * j := by
    rw [abs_div, abs_of_pos hV, div_le_iff₀ hV]
    rw [abs_of_pos hV] at hJ
    have hm := mul_le_mul_of_nonneg_left hUabs hj
    nlinarith only [hJ, hm]
  have hQerr : |Q₀ * (U / V - r₀)| ≤ 20 * Θ ^ 2 * η := by
    rw [abs_mul]
    have hh := mul_le_mul hQ₀ hr (abs_nonneg _) (by positivity : 0 ≤ 2 * Θ ^ 2)
    nlinarith only [hh]
  have hid : J / V - (P₀ + β + Q₀ * r₀) =
      (J - ((P₀ + β) * V + Q₀ * U)) / V + Q₀ * (U / V - r₀) := by field_simp; ring
  rw [hid]
  exact (abs_add_le _ _).trans (add_le_add hJdiv hQerr)

/-- The third normalized velocity ratio follows from orthogonality and
the already controlled ray and first velocity ratio. -/
theorem third_ratio_error
    {Θ ρ η P Q N P₀ Q₀ r r₀ : ℝ}
    (hΘ : 1 ≤ Θ) (hρ : 0 ≤ ρ) (hρsmall : ρ ≤ 1 / 2)
    (hη : 0 ≤ η) (hηsmall : η ≤ 1 / 2)
    (hP₀ : |P₀| ≤ Θ ^ 2) (hQ₀ : |Q₀| ≤ 2 * Θ ^ 2)
    (hP : |P - P₀| ≤ ρ) (hQ : |Q - Q₀| ≤ ρ) (hN : |N - 1| ≤ ρ)
    (hr₀ : |r₀| ≤ 4) (hr : |r - r₀| ≤ 10 * η) :
    |r| ≤ 9 ∧ |-(P₀ * r₀ + Q₀)| ≤ 6 * Θ ^ 2 ∧
      |velocityThird P Q N r 1| ≤ 60 * Θ ^ 2 ∧
      |velocityThird P Q N r 1 - (-(P₀ * r₀ + Q₀))| ≤ (32 * ρ + 20 * η) * Θ ^ 2 := by
  have hΘ2 : 1 ≤ Θ ^ 2 := one_le_pow₀ hΘ
  have hrabs : |r| ≤ 9 := by linarith only [abs_sub_abs_le_abs_sub r r₀, hr, hr₀, hηsmall]
  have hw₀ : |-(P₀ * r₀ + Q₀)| ≤ 6 * Θ ^ 2 := by
    rw [abs_neg]
    have hh := abs_add_le (P₀ * r₀) Q₀
    rw [abs_mul] at hh
    have hm := mul_le_mul hP₀ hr₀ (abs_nonneg _) (sq_nonneg Θ)
    nlinarith only [hh, hm, hQ₀]
  obtain ⟨hn, _, _, _, hw, _, _⟩ :=
    geometric_bounds (ε := 0) (U := r) (V := 1) hΘ hρ hρsmall hP₀ hQ₀ hP hQ hN
  have hwabs : |velocityThird P Q N r 1| ≤ 60 * Θ ^ 2 := by
    norm_num only [abs_one] at hw
    have hm := mul_le_mul_of_nonneg_left hrabs (by positivity : 0 ≤ 6 * Θ ^ 2)
    nlinarith only [hw, hm]
  have hNpos : 0 < N := by linarith only [hn]
  have hNne : N ≠ 0 := ne_of_gt hNpos
  let w₀ := -(P₀ * r₀ + Q₀)
  have hPr := PDE.Analysis.abs_mul_sub_mul_le_of_le hP hr hP₀ hrabs
  have hNw : |(N - 1) * w₀| ≤ 6 * ρ * Θ ^ 2 := by
    rw [abs_mul]
    have hh := mul_le_mul hN hw₀ (abs_nonneg _) hρ
    nlinarith only [hh]
  have hsum : |(P * r - P₀ * r₀) + (Q - Q₀) + (N - 1) * w₀| ≤
      (16 * ρ + 10 * η) * Θ ^ 2 := by
    have h₁ := abs_add_le (P * r - P₀ * r₀) (Q - Q₀)
    have h₂ := abs_add_le ((P * r - P₀ * r₀) + (Q - Q₀)) ((N - 1) * w₀)
    have hm := mul_le_mul_of_nonneg_left hΘ2 (by positivity : 0 ≤ 10 * ρ)
    nlinarith only [h₁, h₂, hPr, hQ, hNw, hm]
  refine ⟨hrabs, hw₀, hwabs, ?_⟩
  have hid : velocityThird P Q N r 1 - w₀ =
      -((P * r - P₀ * r₀) + (Q - Q₀) + (N - 1) * w₀) / N := by
    cas [velocityThird, w₀]
  change |velocityThird P Q N r 1 - w₀| ≤ _
  rw [hid, abs_div, abs_neg, abs_of_pos hNpos, div_le_iff₀ hNpos]
  have hm := mul_le_mul_of_nonneg_left hn
    (by positivity : 0 ≤ (32 * ρ + 20 * η) * Θ ^ 2)
  nlinarith only [hsum, hm]

/-- A normalized parent-gradient row applied to the velocity ratios. -/
@[expose] def rowAction (A : Fin 3 → Fin 3 → ℝ) (i : Fin 3) (r w : ℝ) : ℝ :=
  A i 0 * r + A i 1 + A i 2 * w

/-- Rowwise control of the normalized parent action on the new velocity. -/
private theorem normalized_action_error
    {Θ e β r w : ℝ} {A : Fin 3 → Fin 3 → ℝ}
    (hΘ : 1 ≤ Θ) (he : 0 ≤ e) (hr : |r| ≤ 9) (hw : |w| ≤ 60 * Θ ^ 2)
    (hA : ∀ i j, |A i j - idealVelocityEntry β i j| ≤ e) :
    |rowAction A 0 r w - 1| ≤ 70 * e * Θ ^ 2 ∧
    |rowAction A 1 r w - r| ≤ 70 * e * Θ ^ 2 ∧
    |rowAction A 2 r w - β| ≤ 70 * e * Θ ^ 2 := by
  have hΘ2 : 1 ≤ Θ ^ 2 := one_le_pow₀ hΘ
  have hnorm : norm3 r 1 w ≤ 70 * Θ ^ 2 := by
    unfold norm3
    norm_num only [abs_one]
    nlinarith only [hr, hw, hΘ2]
  have hrow : ∀ i, |(A i 0 - idealVelocityEntry β i 0) * r +
      (A i 1 - idealVelocityEntry β i 1) * 1 + (A i 2 - idealVelocityEntry β i 2) * w| ≤
      70 * e * Θ ^ 2 := by
    intro i
    have hh := three_term_bound (p := r) (q := 1) (n := w) (hA i 0) (hA i 1) (hA i 2)
    have hm := mul_le_mul_of_nonneg_left hnorm he
    nlinarith only [hh, hm]
  have h0 := hrow 0
  have h1 := hrow 1
  have h2 := hrow 2
  norm_num [idealVelocityEntry, Fin.ext_iff] at h0 h1 h2
  constructor
  · convert! h0 using 1
    unfold rowAction
    congr 1
    ring
  constructor
  · convert! h1 using 1
    unfold rowAction
    congr 1
    ring
  · convert! h2 using 1
    unfold rowAction
    congr 1
    ring

/-- The cross-product numerator for the next normalized coupling.
The middle argument `Tq` denotes ε times the physical middle component. -/
@[expose] def frameCrossNumerator (ε P Q N r w Tp Tq Tn : ℝ) : ℝ :=
  (-N + ε ^ 2 * Q * w) * Tp + (N * r - P * w) * Tq + (P - ε ^ 2 * Q * r) * Tn

/-- The ideal next-frame cross numerator in original scalar coordinates. -/
@[expose] def idealCrossNumerator (β P Q r : ℝ) : ℝ :=
  -1 + β * P + (1 + P ^ 2) * r ^ 2 + P * Q * r

/-- Quantitative stability of the exact cross-product numerator. -/
private theorem frame_cross_numerator_error
    {Θ ρ η σ ε β P Q N P₀ Q₀ r r₀ w Tp Tq Tn : ℝ}
    (hΘ : 1 ≤ Θ) (hρ : 0 ≤ ρ) (hη : 0 ≤ η) (hσ : 0 ≤ σ)
    (hP₀ : |P₀| ≤ Θ ^ 2) (hP : |P - P₀| ≤ ρ) (hQ : |Q| ≤ 3 * Θ ^ 2)
    (hN : |N - 1| ≤ ρ) (hr₀ : |r₀| ≤ 4) (hrabs : |r| ≤ 9)
    (hr : |r - r₀| ≤ 10 * η) (hwabs : |w| ≤ 60 * Θ ^ 2)
    (hw₀ : |-(P₀ * r₀ + Q₀)| ≤ 6 * Θ ^ 2)
    (hw : |w - (-(P₀ * r₀ + Q₀))| ≤ (32 * ρ + 20 * η) * Θ ^ 2)
    (hTp : |Tp - 1| ≤ σ) (hTq : |Tq - r₀| ≤ σ + 10 * η) (hTn : |Tn - β| ≤ σ)
    (hTpabs : |Tp| ≤ 2) (hTqabs : |Tq| ≤ 10) (hTnabs : |Tn| ≤ 2) :
    |frameCrossNumerator ε P Q N r w Tp Tq Tn - idealCrossNumerator β P₀ Q₀ r₀| ≤
      (1100 * ρ + 400 * η + 12 * σ + 500 * ε ^ 2) * Θ ^ 4 := by
  have hΘ4 : 1 ≤ Θ ^ 4 := one_le_pow₀ hΘ
  have h24 : Θ ^ 2 ≤ Θ ^ 4 := pow_le_pow_right₀ hΘ (by decide)
  let w₀ := -(P₀ * r₀ + Q₀)
  let c₀ := -N + ε ^ 2 * Q * w
  let c₁ := N * r - P * w
  let c₂ := P - ε ^ 2 * Q * r
  let c₁₀ := r₀ - P₀ * w₀
  have hQw : |ε ^ 2 * Q * w| ≤ 180 * ε ^ 2 * Θ ^ 4 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ε)]
    have hh := mul_le_mul hQ hwabs (abs_nonneg _) (by positivity : 0 ≤ 3 * Θ ^ 2)
    have hm := mul_le_mul_of_nonneg_left hh (sq_nonneg ε)
    nlinarith only [hm]
  have hQr : |ε ^ 2 * Q * r| ≤ 27 * ε ^ 2 * Θ ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ε)]
    have hh := mul_le_mul hQ hrabs (abs_nonneg _) (by positivity : 0 ≤ 3 * Θ ^ 2)
    have hm := mul_le_mul_of_nonneg_left hh (sq_nonneg ε)
    nlinarith only [hm]
  have hc₀ : |c₀ - (-1)| ≤ ρ + 180 * ε ^ 2 * Θ ^ 4 := by grind
  have hc₂ : |c₂ - P₀| ≤ ρ + 27 * ε ^ 2 * Θ ^ 2 := by
    rw [show c₂ - P₀ = (P - P₀) - ε ^ 2 * Q * r by dsimp [c₂]; ring]
    linarith only [abs_sub (P - P₀) (ε ^ 2 * Q * r), hP, hQr]
  have hNr := PDE.Analysis.abs_mul_sub_mul_le_of_le hN hr (by norm_num : |(1 : ℝ)| ≤ 1) hrabs
  have hPw := PDE.Analysis.abs_mul_sub_mul_le_of_le hP hw hP₀ hwabs
  have hc₁ : |c₁ - c₁₀| ≤ (101 * ρ + 30 * η) * Θ ^ 4 := by
    rw [show c₁ - c₁₀ = (N * r - r₀) - (P * w - P₀ * w₀) by dsimp [c₁, c₁₀]; ring]
    have hh := abs_sub (N * r - r₀) (P * w - P₀ * w₀)
    have hm₁ := mul_le_mul_of_nonneg_left hΘ4 (by positivity : 0 ≤ 9 * ρ)
    have hm₂ := mul_le_mul_of_nonneg_left h24 (by positivity : 0 ≤ 60 * ρ)
    have hm₃ := mul_le_mul_of_nonneg_left hΘ4 (by positivity : 0 ≤ 10 * η)
    norm_num only [one_mul] at hNr
    nlinarith only [hh, hNr, hPw, hm₁, hm₂, hm₃]
  have hc₁₀ : |c₁₀| ≤ 10 * Θ ^ 4 := by
    have hh := abs_sub r₀ (P₀ * w₀)
    rw [abs_mul] at hh
    have hm := mul_le_mul hP₀ hw₀ (abs_nonneg _) (sq_nonneg Θ)
    change |r₀ - P₀ * w₀| ≤ _
    nlinarith only [hh, hr₀, hm, hΘ4]
  have hS₀ := PDE.Analysis.abs_mul_sub_mul_le_of_le hc₀ hTp (by norm_num : |(-1 : ℝ)| ≤ 1) hTpabs
  have hS₁ := PDE.Analysis.abs_mul_sub_mul_le_of_le hc₁ hTq hc₁₀ hTqabs
  have hS₂ := PDE.Analysis.abs_mul_sub_mul_le_of_le hc₂ hTn hP₀ hTnabs
  have hsum := abs_add_le (c₀ * Tp - (-1) * 1) (c₁ * Tq - c₁₀ * r₀)
  have hsum' := abs_add_le ((c₀ * Tp - (-1) * 1) + (c₁ * Tq - c₁₀ * r₀))
    (c₂ * Tn - P₀ * β)
  have hid : frameCrossNumerator ε P Q N r w Tp Tq Tn - idealCrossNumerator β P₀ Q₀ r₀ =
      (c₀ * Tp - (-1) * 1) + (c₁ * Tq - c₁₀ * r₀) + (c₂ * Tn - P₀ * β) := by
    dsimp [frameCrossNumerator, idealCrossNumerator, c₀, c₁, c₂, c₁₀, w₀]
    ring
  rw [hid]
  have hmρ := mul_le_mul_of_nonneg_left hΘ4 (by positivity : 0 ≤ 4 * ρ)
  have hmσ := mul_le_mul_of_nonneg_left hΘ4 hσ
  have hmσ2 := mul_le_mul_of_nonneg_left h24 hσ
  have hmε := mul_le_mul_of_nonneg_left h24 (by positivity : 0 ≤ 54 * ε ^ 2)
  have hpρ : 0 ≤ 86 * ρ * Θ ^ 4 := by positivity
  have hpε : 0 ≤ 86 * ε ^ 2 * Θ ^ 4 := by positivity
  nlinarith only [hsum, hsum', hS₀, hS₁, hS₂, hmρ, hmσ, hmσ2, hmε, hpρ, hpε]

/-- The cross numerator bound with every velocity-ratio and parent-action
estimate derived from ray, state, and matrix coefficient errors. -/
theorem frame_cross_error_from_matrix
    {Θ ρ η e ε β P Q N P₀ Q₀ r r₀ : ℝ} {A : Fin 3 → Fin 3 → ℝ}
    (hΘ : 1 ≤ Θ) (hρ : 0 ≤ ρ) (hρsmall : ρ ≤ 1 / 2)
    (hη : 0 ≤ η) (hηsmall : η ≤ 1 / 2) (he : 0 ≤ e)
    (hsmall : 70 * e * Θ ^ 2 ≤ 1) (hβ : |β| ≤ 1)
    (hP₀ : |P₀| ≤ Θ ^ 2) (hQ₀ : |Q₀| ≤ 2 * Θ ^ 2)
    (hP : |P - P₀| ≤ ρ) (hQ : |Q - Q₀| ≤ ρ) (hN : |N - 1| ≤ ρ)
    (hr₀ : |r₀| ≤ 4) (hr : |r - r₀| ≤ 10 * η)
    (hA : ∀ i j, |A i j - idealVelocityEntry β i j| ≤ e) :
    let w := velocityThird P Q N r 1
    |frameCrossNumerator ε P Q N r w (rowAction A 0 r w) (rowAction A 1 r w) (rowAction A 2 r w) -
      idealCrossNumerator β P₀ Q₀ r₀| ≤
        (1100 * ρ + 400 * η + 840 * e * Θ ^ 2 + 500 * ε ^ 2) * Θ ^ 4 := by
  let w := velocityThird P Q N r 1
  obtain ⟨hrabs, hw₀, hwabs, hw⟩ := third_ratio_error hΘ hρ hρsmall hη hηsmall
    hP₀ hQ₀ hP hQ hN hr₀ hr
  obtain ⟨hTp, hTq, hTn⟩ := normalized_action_error hΘ he hrabs hwabs hA
  have hTq' : |rowAction A 1 r w - r₀| ≤ 70 * e * Θ ^ 2 + 10 * η := by
    linarith only [abs_sub_le (rowAction A 1 r w) r r₀, hTq, hr]
  have hTpabs : |rowAction A 0 r w| ≤ 2 := by
    linarith only [abs_sub_abs_le_abs_sub (rowAction A 0 r w) 1, (abs_one : |(1 : ℝ)| = 1), hTp,
      hsmall]
  have hTqabs : |rowAction A 1 r w| ≤ 10 := by
    linarith only [abs_sub_abs_le_abs_sub (rowAction A 1 r w) r, hTq, hsmall, hrabs]
  have hTnabs : |rowAction A 2 r w| ≤ 2 := by
    linarith only [abs_sub_abs_le_abs_sub (rowAction A 2 r w) β, hTn, hsmall, hβ]
  have hQabs : |Q| ≤ 3 * Θ ^ 2 := by
    linarith only [abs_sub_abs_le_abs_sub Q Q₀, hQ, hQ₀, hρsmall, one_le_pow₀ (n := 2) hΘ]
  have hh := frame_cross_numerator_error (ε := ε) hΘ hρ hη
    (by positivity : 0 ≤ 70 * e * Θ ^ 2) hP₀ hP hQabs hN hr₀ hrabs hr hwabs hw₀ hw
    hTp hTq' hTn hTpabs hTqabs hTnabs
  dsimp only
  nlinarith only [hh]

/-- Squared norm of the normalized velocity direction. -/
@[expose] def velocityDirectionNormSq (ε r w : ℝ) : ℝ := 1 + ε ^ 2 * (r ^ 2 + w ^ 2)

/-- The normalization `Ev = 1 + ε² (r² + w3²)` of (4.30) is within
`3681 ε² Θ^4` of one. -/
theorem velocity_direction_norm_bound
    {Θ ε r w : ℝ} (hΘ : 1 ≤ Θ) (hr : |r| ≤ 9) (hw : |w| ≤ 60 * Θ ^ 2) :
    1 ≤ velocityDirectionNormSq ε r w ∧
      velocityDirectionNormSq ε r w - 1 ≤ 3681 * ε ^ 2 * Θ ^ 4 := by
  have hΘ4 : 1 ≤ Θ ^ 4 := one_le_pow₀ hΘ
  have hr2 : r ^ 2 ≤ 81 := by cega
  have hw2 : w ^ 2 ≤ 3600 * Θ ^ 4 := by
    have hh := (sq_le_sq₀ (abs_nonneg w) (by positivity : 0 ≤ 60 * Θ ^ 2)).mpr hw
    rw [sq_abs] at hh
    nlinarith only [hh]
  have hsum : r ^ 2 + w ^ 2 ≤ 3681 * Θ ^ 4 := by nlinarith only [hr2, hw2, hΘ4]
  have hm := mul_le_mul_of_nonneg_left hsum (sq_nonneg ε)
  unfold velocityDirectionNormSq
  constructor
  · nlinarith only [mul_nonneg (sq_nonneg ε) (add_nonneg (sq_nonneg r) (sq_nonneg w))]
  · nlinarith only [hm]

end Euler.PacketFrameStability

end

end
