/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import NavierStokes.ForceCurl.ChartCurl
import Questions.NavierStokes

/-!
# The chart curl of the residual of every stage oscillates at good points

## Motivation

Questions `force` and `truncation` (Hou's second and fourth questions; thought experiments
`no-force`, `truncate-cycles`): is the curl of the force that is left after `J` correction
cycles different from zero near the singular point? This module proves the estimate behind the
answer, on the chart of a band `n`: at a good chart point the curl of the residual of stage `J`
differs between two angles by at least `exp (-C n²)`, with `C` independent of the stage.

## The idea

Near an active carrier point of a label, the part of the stage residual that depends on the
angle is the error that switches on the pulse of the label, plus a remainder. The curl of this
error is `Re ((curl E + i K nΦ × E) e^{iKΦ})`, with `E` the switch-on coefficient, `K` the
frequency and `nΦ` the phase normal: the derivative of the fast phase gains the factor `K`.
`E` is tangent to the phase, `nΦ · E = 0`, so one component of `i K nΦ × E` has modulus at
least `|K| ‖nΦ‖ ‖E 0‖ / 2`, and two angles realize twice the modulus of a coefficient of the
carrier. At good points, for each stage and all large bands, the slow curl of `E` and the curl
of the remainder are absorbed. `exp (-C n²)` tends to zero faster than every power of the scale
`Q_n = 2^(-n)`: this is a quantitative nonvanishing bound, not growth of the curl.

The steps of this module: `chartCurl_stageResidual_sub` (near a carrier point the difference
of the curl between two angles sees one label), `exists_mainCoefficient_ge` (the main term),
`exists_curl_sub_ge` (the two angles), and `exists_slowCurl_le`, `exists_remainder_curl_le` (the
errors: the error terms carry the envelope). Two steps are in
`NavierStokes.ForceCurl.ChartCurl`, with the definition of the chart curl:
`chartCurl_gaussianBlock_character` (the curl of the switch-on error) and `exists_dirNorm_le`
(the graph directions cost a small power of the band scale).

## Main results

The names are in the namespace `NavierStokes.ForceCurl`. The statements are for the
construction with a budget `B` and a threshold `N0`; above the geometric threshold means
`SelectedCarrierGeometry.geometricThreshold ≤ N0`. A label is active in band `n` when it belongs
to the labels of the chart of band `n`. `K` and `nΦ` are the frequency and the phase normal of
the label, `E` is its switch-on coefficient, and `P_l` is its envelope. `εₙ = Q_n^h` is the
small parameter of the band, `growthₙ(p)` is the growth factor of the strip at the chart point
`p`, and `ζ` is the radial weight of the strip.

* **definition** `NavierStokes.ForceCurl.remainder`: `remainder B N0 J l n` is the residual
  block of the label `l` at stage `J` plus the field of the Gaussian coefficients that the
  cycles before stage `J` add. With the Gaussian error of stage zero it is the part of the
  chart residual of stage `J` that depends on the angle near the carrier of the label.
* **construction** `NavierStokes.ForceCurl.exists_goodPoint_curl_oscillation_ge`: above the
  geometric threshold, for every `M > 0` there is `C ≥ 1` (depending on `B`, `N0`, `M`, not on
  the stage) such that for every stage `J` there is `N` with: at every good point with this `M`
  (`ResidualOscillation.GoodPoint B N0 M n l p κ`) of every band `n ≥ N`, the chart curl of the
  residual of stage `J` differs between two angles, in one component, by at least `exp (-C n²)`.
* **construction** `NavierStokes.ForceCurl.chartCurl_stageResidual_sub`: above the geometric
  threshold, from the residual band on, for every stage `J`, at every chart point of the strip
  in the carrier of a label that is active in the band, and for every two angles: the
  difference of the chart curl of the residual of stage `J` at the two angles is the difference
  of the chart curl of the Gaussian error of stage zero of the label plus the difference of
  the chart curl of its remainder.
* **construction** `NavierStokes.ForceCurl.exists_curl_sub_ge`: under the same hypotheses, if
  component `i` of the chart curl of the remainder is at most `ρ` in modulus at every angle
  over the chart point `p`, there are two angles at which component `i` of the chart curl of
  the residual of stage `J` differs by at least `2 ‖Z_i‖ - 2 ρ`, with
  `Z = mainCoefficient l n p`.
* **construction** `NavierStokes.ForceCurl.exists_mainCoefficient_ge`: at every good point, for
  one component `i`, `|K| ‖nΦ‖ ‖E 0‖ / 2 - ‖slowCurl i‖ ≤ ‖mainCoefficient i‖`, with `E` and `nΦ`
  at the angle zero.
* **construction** `NavierStokes.ForceCurl.exists_slowCurl_le`: there are `C ≥ 0` and `k` such
  that in every band `n`, for every label `l` that is active in band `n` and every chart point
  `p` of the strip that has a lattice copy with torus coordinates in the core of the clock
  window, each component of `slowCurl l n p` has modulus at most `dirNorm` times
  `C εₙ^(1/2) growthₙ(p)ᵏ √(ζ p) P_l n p`.
* **construction** `NavierStokes.ForceCurl.exists_remainder_curl_le`: above the geometric
  threshold, for every stage `J` there are `C ≥ 0` and `k` such that in every band `n`, for
  every label `l` that is active in band `n`, every chart point `p` of the strip and every
  angle, each component of the chart curl of the remainder has modulus at most
  `dirNorm + |K| ‖nΦ‖` times `C εₙ^(1/2 + 1/10) growthₙ(p)ᵏ √(ζ p) P_l n p`.

## Relations

Uses `NavierStokes.ForceCurl.GoodPoint` and the good points of
`NavierStokes.ResidualOscillation`. It is the estimate of
`NavierStokes.StageOscillation.exists_stage_goodPoint_oscillation_ge` one derivative up.
`NavierStokes.ForceCurl.exists_curl_ge_near` uses it with the `M` of
`NavierStokes.PhysicalOscillation.exists_goodPoint_graph_near`.

From `NavierStokes.ForceCurl.ChartCurl` this module uses the definitions (`chartCurl`,
`stageResidual`, the graph directions, `dirNorm`, `freq`, `slowCurl`, `mainCoefficient`,
`carrierField`) and these results: `chartCurl_gaussianBlock_character` in `exists_curl_sub_ge`;
`norm_mul_norm_le_normalCross` in `exists_mainCoefficient_ge`; `abs_chartCurl_field_le` in
`exists_chartCurl_field_le`; `norm_cylindricalCurl_le` in `exists_slowCurl_le`;
`exists_dirNorm_le` in `exists_goodPoint_curl_oscillation_ge`; `realCurl_congr`,
`realCurl_sub`, `realCurl_add`, `chartCurl_shift` and `gaussianBlock_differentiableAt` in
`chartCurl_stageResidual_sub`; `carrierField_differentiableAt` and `realCurl_add` for the
remainder; `dirNorm_nonneg` in the bounds.

Inside the module: `exists_goodPoint_curl_oscillation_ge` follows from `exists_curl_sub_ge`,
`exists_mainCoefficient_ge`, `exists_slowCurl_le` and `exists_remainder_curl_le`.
`exists_curl_sub_ge` follows from `chartCurl_stageResidual_sub`, and that from
`eventually_stageResidual_sub` and `blocks_eq`. `exists_remainder_curl_le` follows from
`exists_chartCurl_field_le`, applied to the residual block and to the Gaussian increment.

## What stays open

The bound is at good points, for two angles and a component that are not specified. Good points
with one suitable `M` exist in every large band; they are not asserted for every `M`. `C` and
`N` are not computed, and `N` may grow with the stage.

## Implementation notes

Supporting lemmas:

* `eventually_stageResidual_sub`, `blocks_eq`: near a carrier point of an active label, the
  difference of the chart residual of stage `J` between two angles is that of the Gaussian
  error of stage zero of the label plus its remainder.
* `source_oscillation_eq`, `remainder_eq`: the remainder is the sum of two carrier fields, of
  the coefficients of the residual block and of the Gaussian increment.
* `source_smooth`, `increment_smooth`, `remainder_differentiableAt`,
  `stageResidual_differentiableAt`: smoothness of the coefficients on the strip and
  differentiability of the fields at the points of the lifted strip.
* `exists_chartCurl_field_le`: from bounds for the values and the first derivatives of the
  coefficients, with the envelope, to a bound for the chart curl of a carrier field.
* `absorb_curl`, `slow_term_le`, `curl_absorption` (private): the comparison of scales at a
  good point, as inequalities between real numbers.
-/

open NavierStokes.LocalSignedRequest (Point)
open NavierStokes.SelectedInitialization (Index)

noncomputable section

namespace NavierStokes.ForceCurl

open Set Filter CorrectionState CorrectionStep CorrectionInitialization
open ResidualOscillation (GoodPoint gaussianCoefficient)
open StageOscillation (stage)
open SelectedCycleResidualBounds (source)
open scoped Topology ContDiff BigOperators

open NavierStokes.ResidualOscillation (exp_le_const exp_neg_le_mul_div_mul)
open NavierStokes.SelectedCycleResidualBounds (realization_native_smooth)

/-! ## Real inequalities for the comparison of scales -/

/-- **Absorption.** Let the main term be `KN E0` with `A e / s P ≤ E0` and `c ≤ KN e`. If the
error `T` is at most `CS sᵃ u P + CP sᵃ u (KN e P)` and `sᵃ⁺¹ u` is small against `c A / CS` and
`A / CP`, then `c A / (2 s) P ≤ KN E0 - T`. -/
private theorem absorb_curl {A c CS CP s u P e KN E0 T : ℝ} {a : ℕ}
    (hs : 1 ≤ s) (hP : 0 ≤ P) (hA : 0 ≤ A) (hKN : 0 ≤ KN) (hKe : 0 ≤ KN * e)
    (hE0 : A * e / s * P ≤ E0) (hc : c ≤ KN * e)
    (hT : T ≤ CS * s ^ a * u * P + CP * s ^ a * u * (KN * e * P))
    (hS : CS * (s ^ (a + 1) * u) ≤ c * A / 4) (hPh : CP * (s ^ (a + 1) * u) ≤ A / 4) :
    c * A / 2 / s * P ≤ KN * E0 - T := by
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  have hq : 0 ≤ P / s := div_nonneg hP hs0.le
  have h1 : CS * s ^ a * u * P = CS * (s ^ (a + 1) * u) * (P / s) := by
    field_simp
    ring
  have h2 : CP * s ^ a * u * (KN * e * P) = CP * (s ^ (a + 1) * u) * (KN * e * (P / s)) := by
    field_simp
    ring
  have h3 : CS * (s ^ (a + 1) * u) * (P / s) ≤ c * A / 4 * (P / s) :=
    mul_le_mul_of_nonneg_right hS hq
  have h4 : CP * (s ^ (a + 1) * u) * (KN * e * (P / s)) ≤ A / 4 * (KN * e * (P / s)) :=
    mul_le_mul_of_nonneg_right hPh (mul_nonneg hKe hq)
  have h5 : KN * (A * e / s * P) ≤ KN * E0 := mul_le_mul_of_nonneg_left hE0 hKN
  have h6 : KN * (A * e / s * P) = A * (KN * e * (P / s)) := by
    field_simp
  have h7 : c * (A * (P / s)) ≤ KN * e * (A * (P / s)) :=
    mul_le_mul_of_nonneg_right hc (mul_nonneg hA hq)
  have h8 : c * A / 2 / s * P = c * (A * (P / s)) / 2 := by
    field_simp
  rw [h8]
  linarith [h1, h2, h3, h4, h5, h6, h7]

/-- **A slow error term.** If `m ≤ C Mᵏ (x u) sᵏ P` and `D x ≤ CD (M s)^kD`, then
`D m ≤ C CD M^(k + kD) sᵃ u P` for `k + kD ≤ a` and `s ≥ 1`. -/
private theorem slow_term_le {D x CD M s u P C m : ℝ} {k kD a : ℕ} (hD : 0 ≤ D) (hC : 0 ≤ C)
    (hM : 0 ≤ M) (hs : 1 ≤ s) (hu : 0 ≤ u) (hP : 0 ≤ P) (hCD : 0 ≤ CD)
    (hm : m ≤ C * M ^ k * (x * u) * s ^ k * P) (hDx : D * x ≤ CD * (M * s) ^ kD)
    (hka : k + kD ≤ a) :
    D * m ≤ C * CD * M ^ (k + kD) * s ^ a * u * P := by
  have hs0 : 0 ≤ s := zero_le_one.trans hs
  have h0 : 0 ≤ C * M ^ k * s ^ k * u * P :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC (pow_nonneg hM _)) (pow_nonneg hs0 _)) hu) hP
  have hpow : s ^ (k + kD) ≤ s ^ a := pow_le_pow_right₀ hs hka
  have h1 : 0 ≤ C * CD * M ^ (k + kD) * u * P :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC hCD) (pow_nonneg hM _)) hu) hP
  calc
    D * m ≤ D * (C * M ^ k * (x * u) * s ^ k * P) := mul_le_mul_of_nonneg_left hm hD
    _ = C * M ^ k * s ^ k * u * P * (D * x) := by ring
    _ ≤ C * M ^ k * s ^ k * u * P * (CD * (M * s) ^ kD) := mul_le_mul_of_nonneg_left hDx h0
    _ = C * CD * M ^ (k + kD) * u * P * s ^ (k + kD) := by
      rw [mul_pow, pow_add, pow_add]
      ring
    _ ≤ C * CD * M ^ (k + kD) * u * P * s ^ a := mul_le_mul_of_nonneg_left hpow h1
    _ = C * CD * M ^ (k + kD) * s ^ a * u * P := by ring

/-- **The absorption at a good point, in real numbers.** Write `e = ε^(1/2)`, `u = ε^(1/10)`.
Let the main term be `KN E0` with `A e / S P ≤ E0` and `c ≤ KN e`, and let the errors be
`sc ≤ D m0` and `(D + KN) m1` with `m0 ≤ C₀ Mᵏ⁰ e Sᵏ⁰ P`, `m1 ≤ C₁ Mᵏ¹ e u Sᵏ¹ P` and
`D ε^(2/5) ≤ CD (M S)^kD`. If `S^(k₀ + k₁ + kD + 1) u` is small against the constants, then
`c A / (2 S) P ≤ Δ` for every `Δ ≥ 2 Z - 2 (D + KN) m1` with `Z ≥ KN E0 / 2 - sc`. -/
private theorem curl_absorption {A c M S ε P KN E0 D m0 m1 sc Z Δ C₀ C₁ CD : ℝ}
    {k₀ k₁ kD : ℕ} (hS : 1 ≤ S) (hε : 0 < ε) (hε1 : ε ≤ 1) (hP : 0 ≤ P) (hA : 0 ≤ A)
    (hM : 0 ≤ M) (hD : 0 ≤ D) (hKN : 0 ≤ KN) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hCD : 0 ≤ CD)
    (hE0 : A * ε ^ (1 / 2 : ℝ) / S * P ≤ E0) (hc : c ≤ KN * ε ^ (1 / 2 : ℝ))
    (hm0 : m0 ≤ C₀ * M ^ k₀ * ε ^ (1 / 2 : ℝ) * S ^ k₀ * P)
    (hm1 : m1 ≤ C₁ * M ^ k₁ * (ε ^ (1 / 2 : ℝ) * ε ^ (1 / 10 : ℝ)) * S ^ k₁ * P)
    (hDx : D * ε ^ (2 / 5 : ℝ) ≤ CD * (M * S) ^ kD)
    (hsm₁ : S ^ (k₀ + k₁ + kD + 1) * ε ^ (1 / 10 : ℝ) <
      c * A / (4 * (2 * (C₀ * CD * M ^ (k₀ + kD)) + 2 * (C₁ * CD * M ^ (k₁ + kD))) + 1))
    (hsm₂ : S ^ (k₀ + k₁ + kD + 1) * ε ^ (1 / 10 : ℝ) < A / (4 * (2 * (C₁ * M ^ k₁)) + 1))
    (hi : KN * E0 / 2 - sc ≤ Z) (hsl : sc ≤ D * m0)
    (hθ : 2 * Z - 2 * ((D + KN) * m1) ≤ Δ) :
    c * A / 2 / S * P ≤ Δ := by
  have hS0 : 0 ≤ S := zero_le_one.trans hS
  have hu0 : 0 ≤ ε ^ (1 / 10 : ℝ) := Real.rpow_nonneg hε.le _
  have hu1 : ε ^ (1 / 10 : ℝ) ≤ 1 := Real.rpow_le_one hε.le hε1 (by norm_num)
  have hx0 : 0 ≤ ε ^ (2 / 5 : ℝ) := Real.rpow_nonneg hε.le _
  have hsplit : ε ^ (1 / 2 : ℝ) = ε ^ (2 / 5 : ℝ) * ε ^ (1 / 10 : ℝ) := by
    rw [← Real.rpow_add hε]
    norm_num
  generalize ε ^ (1 / 10 : ℝ) = u at *
  generalize ε ^ (2 / 5 : ℝ) = x at *
  generalize ε ^ (1 / 2 : ℝ) = e at *
  subst hsplit
  have h0 : 0 ≤ C₁ * M ^ k₁ := mul_nonneg hC₁ (pow_nonneg hM _)
  have hm1' : m1 ≤ C₁ * M ^ k₁ * (x * u) * S ^ k₁ * P :=
    hm1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (mul_nonneg hx0 hu0) hu1) h0)
      (pow_nonneg hS0 _)) hP)
  have ht0 := slow_term_le hD hC₀ hM hS hu0 hP hCD hm0 hDx
    (show k₀ + kD ≤ k₀ + k₁ + kD by omega)
  have ht1 := slow_term_le hD hC₁ hM hS hu0 hP hCD hm1' hDx
    (show k₁ + kD ≤ k₀ + k₁ + kD by omega)
  have ht2 : KN * m1 ≤ C₁ * M ^ k₁ * S ^ (k₀ + k₁ + kD) * u * (KN * (x * u) * P) := by
    have hpow : S ^ k₁ ≤ S ^ (k₀ + k₁ + kD) := pow_le_pow_right₀ hS (by omega)
    calc KN * m1 ≤ KN * (C₁ * M ^ k₁ * (x * u * u) * S ^ k₁ * P) :=
          mul_le_mul_of_nonneg_left hm1 hKN
      _ = C₁ * M ^ k₁ * u * (KN * (x * u) * P) * S ^ k₁ := by ring
      _ ≤ C₁ * M ^ k₁ * u * (KN * (x * u) * P) * S ^ (k₀ + k₁ + kD) :=
          mul_le_mul_of_nonneg_left hpow (mul_nonneg (mul_nonneg h0 hu0)
            (mul_nonneg (mul_nonneg hKN (mul_nonneg hx0 hu0)) hP))
      _ = _ := by ring
  have small : ∀ {C τ y : ℝ}, 0 ≤ C → 0 ≤ y → y < τ / (4 * C + 1) → C * y ≤ τ / 4 := by
    intro C τ y hC hy h
    have h1 := (lt_div_iff₀ (by positivity)).1 h
    linarith
  have hxu0 : 0 ≤ S ^ (k₀ + k₁ + kD + 1) * u := mul_nonneg (pow_nonneg hS0 _) hu0
  have habs := absorb_curl (a := k₀ + k₁ + kD)
    (T := 2 * (D * m0) + 2 * ((D + KN) * m1)) hS hP hA hKN
    (mul_nonneg hKN (mul_nonneg hx0 hu0)) hE0 hc (by linarith)
    (small (by positivity) hxu0 hsm₁) (small (by positivity) hxu0 hsm₂)
  linarith

variable {B N0 : ℕ}

/-! ## The two-angle identity near a carrier point -/

/-- **The two-angle identity on a neighbourhood.** Above the geometric threshold, let `p` be a
chart point of the strip in the carrier of a label `l` that is active in band `n`. For every
shift `δ` of the angle and every angle `θ`, at all points `y` of the lifted chart near `(p, θ)`
the difference of the chart residual of the stage-`J` state at `y` and at `y` shifted by `δ` is
the difference of the residual block of `l` plus the difference of the Gaussian coefficient
field of `l`. -/
theorem eventually_stageResidual_sub (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0)
    (J : ℕ) {n : ℕ} {l : Index B N0}
    (hl : l ∈ (SelectedInitialization.initialCycleState B N0).coefficients.labels n)
    {p : Point} (hp : p ∈ SelectedInitialization.geometry.strip.domain)
    (hc : p ∈ SelectedInitialization.labelCarrier l n) (δ θ : ℝ) :
    ∀ᶠ y : Point × ℝ in 𝓝 (p, θ), ∀ i : Fin 3,
      stageResidual B N0 J n y i - stageResidual B N0 J n (y.1, y.2 + δ) i =
        ((source (stage B N0 J) l).oscillation n y i -
            (source (stage B N0 J) l).oscillation n (y.1, y.2 + δ) i) +
          (coefficientField ((stage B N0 J).coefficients.blocks l)
              ((stage B N0 J).coefficients.gaussian l) n y i -
            coefficientField ((stage B N0 J).coefficients.blocks l)
              ((stage B N0 J).coefficients.gaussian l) n (y.1, y.2 + δ) i) := by
  classical
  have H := StageOscillation.stage_invariant (B := B) hN J
  have hl' : l ∈ (stage B N0 J).coefficients.labels n := by
    rw [StageOscillation.stage_labels]
    exact hl
  have hopen : IsOpen (SelectedInitialization.geometry.strip.domain ∩
      ⋂ k ∈ ((stage B N0 J).coefficients.labels n).filter (· ≠ l),
        (SelectedInitialization.labelCarrier k n)ᶜ) :=
    SelectedInitialization.geometry.strip.isOpen_domain.inter
      (isOpen_biInter_finset fun k _ ↦
        (SelectedInitialization.labelCarrier_closed k n).isOpen_compl)
  have hmem : p ∈ SelectedInitialization.geometry.strip.domain ∩
      ⋂ k ∈ ((stage B N0 J).coefficients.labels n).filter (· ≠ l),
        (SelectedInitialization.labelCarrier k n)ᶜ := by
    refine ⟨hp, mem_iInter₂.2 fun k hk ↦ ?_⟩
    exact ResidualOscillation.notMem_labelCarrier hN (Ne.symm (Finset.mem_filter.1 hk).2) hp hc
  have hev : ∀ᶠ y : Point × ℝ in 𝓝 (p, θ), y.1 ∈ SelectedInitialization.geometry.strip.domain ∩
      ⋂ k ∈ ((stage B N0 J).coefficients.labels n).filter (· ≠ l),
        (SelectedInitialization.labelCarrier k n)ᶜ :=
    (continuous_fst.continuousAt (x := (p, θ))).eventually (hopen.mem_nhds hmem)
  filter_upwards [hev] with y hy i
  obtain ⟨q, ϑ⟩ := y
  obtain ⟨hq, hqk⟩ := hy
  have hk' : ∀ k ∈ (stage B N0 J).coefficients.labels n, k ≠ l →
      q ∉ SelectedInitialization.labelCarrier k n := fun k hk hkl ↦
    mem_iInter₂.1 hqk k (Finset.mem_filter.2 ⟨hk, hkl⟩)
  have hpd := SelectedInitialization.geometry.strip_subset hq
  change stageResidual B N0 J n (q, ϑ) i - stageResidual B N0 J n (q, ϑ + δ) i = _
  rw [ResidualOscillation.fullResidual_sub H hN (StageOscillation.stage_base_angle B N0 J) hq
      ϑ (ϑ + δ) i, H.representation.gaussian, H.representation.gaussian,
    ← Finset.sum_sub_distrib,
    Finset.sum_eq_single_of_mem l hl' (fun k hk hkl ↦ by
      rw [ResidualOscillation.source_oscillation_eq_zero H k n hpd (hk' k hk hkl) ϑ,
        ResidualOscillation.source_oscillation_eq_zero H k n hpd (hk' k hk hkl) (ϑ + δ)]
      simp),
    Finset.sum_eq_single_of_mem l hl' (fun k hk hkl ↦
      ResidualOscillation.gaussianField_sub_eq_zero H k n hpd (hk' k hk hkl) ϑ (ϑ + δ) i)]

/-! ## The remainder: the residual block and the Gaussian increments -/

/-- The remainder of label `l` at stage `J`: the residual block of the label plus the field of
the Gaussian coefficients that the cycles before stage `J` add. Together with the Gaussian error
of stage zero it is the part of the chart residual that depends on the angle near the carrier of
the label. -/
def remainder (B N0 J : ℕ) (l : Index B N0) (n : ℕ) : Point × ℝ → Fin 3 → ℝ := fun y i ↦
  (source (stage B N0 J) l).oscillation n y i +
    (HarmonicFields.field (StageOscillation.gaussianIncrement B N0 J l n i)
      ((SelectedInitialization.primaryBlock l).frequency n)
      ((SelectedInitialization.primaryBlock l).phase n)
      ((SelectedInitialization.primaryBlock l).angularFrequency n) y).re

/-- The residual block of a label plus its Gaussian coefficient field at stage `J` is the
Gaussian error of stage zero plus the remainder. -/
theorem blocks_eq (J : ℕ) (l : Index B N0) (n : ℕ) (y : Point × ℝ) (i : Fin 3) :
    (source (stage B N0 J) l).oscillation n y i +
        coefficientField ((stage B N0 J).coefficients.blocks l)
          ((stage B N0 J).coefficients.gaussian l) n y i =
      (SelectedInitialization.gaussianBlock l).oscillation n y i +
        remainder B N0 J l n y i := by
  obtain ⟨hf, hph, ha⟩ := StageOscillation.stage_carrier B N0 J l
  have hfield : coefficientField ((stage B N0 J).coefficients.blocks l)
      ((stage B N0 J).coefficients.gaussian l) n y i =
      (SelectedInitialization.gaussianBlock l).oscillation n y i +
        (HarmonicFields.field (StageOscillation.gaussianIncrement B N0 J l n i)
          ((SelectedInitialization.primaryBlock l).frequency n)
          ((SelectedInitialization.primaryBlock l).phase n)
          ((SelectedInitialization.primaryBlock l).angularFrequency n) y).re := by
    rw [StageOscillation.coefficientField_congr hf hph ha, StageOscillation.stage_gaussian,
      StageOscillation.coefficientField_add]
    rfl
  rw [hfield]
  unfold remainder
  ring

/-- The residual block of a label at stage `J` is the real part of the field of its
coefficients with the carrier of the primary block of the label. -/
theorem source_oscillation_eq (J : ℕ) (l : Index B N0) (n : ℕ) (y : Point × ℝ) (i : Fin 3) :
    (source (stage B N0 J) l).oscillation n y i =
      (HarmonicFields.field ((source (stage B N0 J) l).velocity n i)
        ((SelectedInitialization.primaryBlock l).frequency n)
        ((SelectedInitialization.primaryBlock l).phase n)
        ((SelectedInitialization.primaryBlock l).angularFrequency n) y).re := by
  obtain ⟨hf, hph, ha⟩ := StageOscillation.stage_carrier B N0 J l
  change (HarmonicFields.field ((source (stage B N0 J) l).velocity n i)
    (((stage B N0 J).coefficients.blocks l).frequency n)
    (((stage B N0 J).coefficients.blocks l).phase n)
    (((stage B N0 J).coefficients.blocks l).angularFrequency n) y).re = _
  rw [hf, hph, ha]

/-- Above the geometric threshold the coefficients of the residual block of a label at stage
`J` are smooth on the strip. -/
theorem source_smooth (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) (J : ℕ)
    (l : Index B N0) (n : ℕ) (i : Fin 3) :
    HarmonicResidual.SmoothCoefficients SelectedInitialization.geometry.strip.domain
      ((source (stage B N0 J) l).velocity n i) := by
  intro j
  have H := StageOscillation.stage_invariant (B := B) hN J
  by_cases hj : j = 0
  · subst hj
    rw [show (source (stage B N0 J) l).velocity n i 0 = 0 from
      HarmonicResidual.residualBlock_zero_mode _ _ _ _ _ _ _]
    exact contDiffOn_const
  · exact (H.residual i j hj).smooth l n

/-- Above the geometric threshold the Gaussian coefficients added after stage zero are smooth
on the strip. -/
theorem increment_smooth (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) (J : ℕ)
    (l : Index B N0) (n : ℕ) (i : Fin 3) :
    HarmonicResidual.SmoothCoefficients SelectedInitialization.geometry.strip.domain
      (StageOscillation.gaussianIncrement B N0 J l n i) :=
  fun j ↦ (StageOscillation.gaussianIncrement_wave (B := B) hN J i j).smooth l n

/-- The remainder is the sum of the carrier fields of the coefficients of the residual block
and of the Gaussian increment. -/
theorem remainder_eq (J : ℕ) (l : Index B N0) (n : ℕ) :
    remainder B N0 J l n = fun y i ↦
      carrierField l n ((source (stage B N0 J) l).velocity n) y i +
        carrierField l n (StageOscillation.gaussianIncrement B N0 J l n) y i := by
  funext y i
  rw [remainder, source_oscillation_eq]

/-- Above the geometric threshold the remainder is differentiable at every point of the lifted
strip. -/
theorem remainder_differentiableAt (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0)
    (J : ℕ) (l : Index B N0) (n : ℕ) {p : Point}
    (hp : p ∈ SelectedInitialization.geometry.strip.domain) (θ : ℝ) (i : Fin 3) :
    DifferentiableAt ℝ (fun y ↦ remainder B N0 J l n y i) (p, θ) := by
  rw [remainder_eq]
  exact (carrierField_differentiableAt l n (source_smooth hN J l n) hp θ i).add
    (carrierField_differentiableAt l n (increment_smooth hN J l n) hp θ i)

/-- Above the geometric threshold, from the residual band on, the chart residual of the
stage-`J` state is differentiable at every point of the lifted strip. -/
theorem stageResidual_differentiableAt (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0)
    (J : ℕ) {n : ℕ} (hn : SelectedCandidateConstruction.residualBand B N0 ≤ n) {p : Point}
    (hp : p ∈ SelectedInitialization.geometry.strip.domain) (θ : ℝ) (i : Fin 3) :
    DifferentiableAt ℝ (fun y ↦ stageResidual B N0 J n y i) (p, θ) := by
  have hsm := realization_native_smooth (StageOscillation.stateRealization_stage (B := B) hN J) hn
  have hmem : (p, θ) ∈ SelectedPolarCoverage.nativeDomain :=
    ⟨⟨SelectedInitialization.geometry.strip_subset hp,
      SelectedInitialization.radius_pos B p hp⟩, mem_univ _⟩
  exact differentiableAt_pi.1 ((hsm.contDiffAt
    (SelectedPolarCoverage.nativeDomain_open.mem_nhds hmem)).differentiableAt (by simp)) i

/-- **From the first jets of the coefficients to the chart curl.** Let `c l n` be three families
of harmonic coefficients on the chart for every label `l` and band `n`, smooth on the strip,
with harmonics in a finite set `s`, such that for every component and harmonic the values and
the first derivatives are bounded by a majorant `C εₙ^(1/2 + 1/10) growthₙ(p)ᵏ √(ζ p) P_l n p`.
Then there are `C ≥ 0` and `k` such that the chart curl of the carrier field of `c l n` at
`(p, θ)`, `p` in the strip, is at most `(dirNorm + |K| ‖nΦ‖)` times the majorant with `C`, `k`. -/
theorem exists_chartCurl_field_le
    (c : Index B N0 → ℕ → Fin 3 → HarmonicFields.Coefficients Point) (s : Finset ℤ)
    (hs : ∀ l n i, (c l n i).support ⊆ s)
    (hc : ∀ l n i, HarmonicResidual.SmoothCoefficients
      SelectedInitialization.geometry.strip.domain (c l n i))
    (hb : ∀ (i : Fin 3) (j : ℤ), ∃ C : ℝ, 0 ≤ C ∧ ∃ k : ℕ, ∀ (l : Index B N0) (n : ℕ)
      (p : Point), p ∈ SelectedInitialization.geometry.strip.domain → ∀ m : ℕ, m ≤ 1 →
      ‖iteratedFDeriv ℝ m (c l n i j) p‖ ≤
        WeightedClasses.majorant SelectedInitialization.geometry.strip
          (fun n p ↦ Real.sqrt (SelectedInitialization.geometry.strip.zeta p) *
            SelectedInitialization.envelope l n p) (1 / 2 + 1 / 10) C k n p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ k : ℕ, ∀ (n : ℕ) (l : Index B N0) (p : Point),
      p ∈ SelectedInitialization.geometry.strip.domain → ∀ (θ : ℝ) (i : Fin 3),
      |chartCurl B n (carrierField l n (c l n)) (p, θ) i| ≤
        (dirNorm B n p + |freq l n| * ‖SelectedInitialization.fullNormal l n (p, 0)‖) *
          WeightedClasses.majorant SelectedInitialization.geometry.strip
            (fun n p ↦ Real.sqrt (SelectedInitialization.geometry.strip.zeta p) *
              SelectedInitialization.envelope l n p) (1 / 2 + 1 / 10) C k n p := by
  classical
  choose C hC k hk using hb
  refine ⟨∑ i' : Fin 3, ∑ j ∈ s, (2 + 3 * |(j : ℝ)|) * C i' j,
    Finset.sum_nonneg fun i' _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (by positivity) (hC i' j),
    ∑ i' : Fin 3, ∑ j ∈ s, k i' j, fun n l p hp θ i ↦ ?_⟩
  have hw0 : 0 ≤ Real.sqrt (SelectedInitialization.geometry.strip.zeta p) *
      SelectedInitialization.envelope l n p :=
    mul_nonneg (Real.sqrt_nonneg _) (SelectedInitialization.envelope_nonneg l n p)
  have hε : 0 < SelectedInitialization.geometry.strip.epsilon n ^ ((1 : ℝ) / 2 + 1 / 10) :=
    Real.rpow_pos_of_pos (SelectedInitialization.geometry.strip.epsilon_pos n) _
  have hg := SelectedInitialization.geometry.strip.one_le_growth n p
  -- `μ`: the common factor of the majorants; each value and first derivative is at most `C μ`
  obtain ⟨μ, hμ⟩ : ∃ μ : ℝ,
      μ = SelectedInitialization.geometry.strip.epsilon n ^ ((1 : ℝ) / 2 + 1 / 10) *
        SelectedInitialization.geometry.strip.growth n p ^ (∑ i' : Fin 3, ∑ j ∈ s, k i' j) *
        (Real.sqrt (SelectedInitialization.geometry.strip.zeta p) *
          SelectedInitialization.envelope l n p) := ⟨_, rfl⟩
  have hμ0 : 0 ≤ μ := by
    rw [hμ]
    exact mul_nonneg (mul_nonneg hε.le (pow_nonneg (zero_le_one.trans hg) _)) hw0
  have hjet : ∀ (i' : Fin 3), ∀ j ∈ s, ∀ m : ℕ, m ≤ 1 →
      ‖iteratedFDeriv ℝ m (c l n i' j) p‖ ≤ C i' j * μ := by
    intro i' j hj m hm
    have hkle : k i' j ≤ ∑ i' : Fin 3, ∑ j ∈ s, k i' j :=
      (Finset.single_le_sum (f := fun j ↦ k i' j) (fun _ _ ↦ Nat.zero_le _) hj).trans
        (Finset.single_le_sum (f := fun i ↦ ∑ j ∈ s, k i j) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ i'))
    refine (hk i' j l n p hp m hm).trans (le_of_le_of_eq (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hg hkle) (mul_nonneg (hC i' j) hε.le))
      hw0) ?_)
    rw [hμ]
    ring
  have hd := dirNorm_nonneg B n p
  have hKN : 0 ≤ |freq l n| * ‖SelectedInitialization.fullNormal l n (p, 0)‖ :=
    mul_nonneg (abs_nonneg _) (norm_nonneg _)
  -- the bound of `abs_chartCurl_field_le`, summed over the components and the harmonics
  calc _ ≤ ∑ i' : Fin 3, ∑ j ∈ s, (dirNorm B n p * ‖fderiv ℝ (c l n i' j) p‖ +
          (dirNorm B n p + 3 * |(j : ℝ)| * |freq l n| *
            ‖SelectedInitialization.fullNormal l n (p, 0)‖) * ‖c l n i' j p‖) :=
        abs_chartCurl_field_le l n (c l n) s (hs l n) (hc l n) hp θ i
    _ ≤ ∑ i' : Fin 3, ∑ j ∈ s,
          (dirNorm B n p + |freq l n| * ‖SelectedInitialization.fullNormal l n (p, 0)‖) *
            ((2 + 3 * |(j : ℝ)|) * C i' j * μ) :=
        Finset.sum_le_sum fun i' _ ↦ Finset.sum_le_sum fun j hj ↦ by
          have h0 := hjet i' j hj 0 zero_le_one
          have h1 := hjet i' j hj 1 le_rfl
          rw [norm_iteratedFDeriv_zero] at h0
          rw [norm_iteratedFDeriv_one] at h1
          have hj0 : 0 ≤ 3 * |(j : ℝ)| := by positivity
          have e1 := mul_le_mul_of_nonneg_left h1 hd
          have e2 := mul_le_mul_of_nonneg_left h0 (add_nonneg hd
            (mul_nonneg (mul_nonneg hj0 (abs_nonneg (freq l n)))
              (norm_nonneg (SelectedInitialization.fullNormal l n (p, 0)))))
          have e3 := mul_nonneg (add_nonneg (mul_nonneg hj0 hd) (mul_nonneg zero_le_two hKN))
            (mul_nonneg (hC i' j) hμ0)
          linarith
    _ = (dirNorm B n p + |freq l n| * ‖SelectedInitialization.fullNormal l n (p, 0)‖) *
          ((∑ i' : Fin 3, ∑ j ∈ s, (2 + 3 * |(j : ℝ)|) * C i' j) * μ) := by
        simp only [Finset.mul_sum, Finset.sum_mul]
    _ = _ := by
        rw [hμ]
        unfold WeightedClasses.majorant
        ring

/-- **The chart curl of the remainder.** Above the geometric threshold, for every stage `J`
there are `C ≥ 0` and `k` such that, for every band `n`, every label `l` that is active in band
`n`, every chart point `p` of the strip, every angle `θ` and every component `i`, the chart curl
of the remainder at `(p, θ)` is at most `(dirNorm + |K| ‖nΦ‖)` times the majorant
`C εₙ^(1/2 + 1/10) growthₙ(p)ᵏ √(ζ p) P_l n p`. -/
theorem exists_remainder_curl_le (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0)
    (J : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ k : ℕ, ∀ (n : ℕ) (l : Index B N0),
      l ∈ (SelectedInitialization.initialCycleState B N0).coefficients.labels n →
      ∀ p : Point, p ∈ SelectedInitialization.geometry.strip.domain → ∀ (θ : ℝ) (i : Fin 3),
      |chartCurl B n (remainder B N0 J l n) (p, θ) i| ≤
        (dirNorm B n p + |freq l n| * ‖SelectedInitialization.fullNormal l n (p, 0)‖) *
          WeightedClasses.majorant SelectedInitialization.geometry.strip
            (fun n p ↦ Real.sqrt (SelectedInitialization.geometry.strip.zeta p) *
              SelectedInitialization.envelope l n p) (1 / 2 + 1 / 10) C k n p := by
  have H := StageOscillation.stage_invariant (B := B) hN J
  -- the residual block: its coefficients have order `1/2 + σ_J`, which is at least `1/2 + 1/10`
  obtain ⟨C₁, hC₁, k₁, h₁⟩ := exists_chartCurl_field_le
    (fun l n ↦ (source (stage B N0 J) l).velocity n)
    (SelectedCycleResidualBounds.modes (stage B N0 J).coefficients.residualBand)
    (fun l n i j hj ↦ SelectedCycleResidualBounds.mem_modes ((H.sourceBand l).1 n i j hj))
    (fun l n i ↦ source_smooth hN J l n i) (fun i j ↦ by
      by_cases hj : j = 0
      · subst hj
        refine ⟨0, le_rfl, 0, fun l n p _ m _ ↦ ?_⟩
        rw [show (source (stage B N0 J) l).velocity n i 0 = 0 from
          HarmonicResidual.residualBlock_zero_mode _ _ _ _ _ _ _]
        simp [WeightedClasses.majorant]
      · obtain ⟨C, hC, k, hk⟩ := (H.residual i j hj).bounds 1
        refine ⟨C, hC, k, fun l n p hp m hm ↦ (hk l n p hp m hm).trans ?_⟩
        exact WeightedClasses.majorant_anti_exponent
          (s := SelectedInitialization.geometry.strip)
          (w := fun n p ↦ Real.sqrt (SelectedInitialization.geometry.strip.zeta p) *
            SelectedInitialization.envelope l n p) hC
          (show (1 : ℝ) / 2 + 1 / 10 ≤ 1 / 2 + SelectedIterationLedger.sigma J by
            linarith [SelectedIterationLedger.sigma_admissible J]) k n (x := p)
          (mul_nonneg (Real.sqrt_nonneg _) (SelectedInitialization.envelope_nonneg l n p)))
  -- the Gaussian coefficients that the cycles before stage `J` add
  obtain ⟨C₂, hC₂, k₂, h₂⟩ := exists_chartCurl_field_le
    (fun l n ↦ StageOscillation.gaussianIncrement B N0 J l n)
    (SelectedCycleResidualBounds.modes (max (stage B N0 J).coefficients.residualBand
      (stage B N0 0).coefficients.residualBand))
    (fun l n i ↦ StageOscillation.gaussianIncrement_support hN J l n i)
    (fun l n i ↦ increment_smooth hN J l n i)
    (fun i j ↦ (StageOscillation.gaussianIncrement_wave (B := B) hN J i j).bounds 1)
  refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, k₁ + k₂, fun n l _ p hp θ i ↦ ?_⟩
  have hadd := StageOscillation.majorant_add_le SelectedInitialization.geometry.strip
    (fun n p ↦ Real.sqrt (SelectedInitialization.geometry.strip.zeta p) *
      SelectedInitialization.envelope l n p) (1 / 2 + 1 / 10) hC₁ hC₂ k₁ k₂ n p
    (mul_nonneg (Real.sqrt_nonneg _) (SelectedInitialization.envelope_nonneg l n p))
  have hsplit : chartCurl B n (remainder B N0 J l n) (p, θ) i =
      chartCurl B n (carrierField l n ((source (stage B N0 J) l).velocity n)) (p, θ) i +
        chartCurl B n (carrierField l n (StageOscillation.gaussianIncrement B N0 J l n))
          (p, θ) i := by
    rw [remainder_eq]
    exact realCurl_add _ _ _ _
      (carrierField_differentiableAt l n (source_smooth hN J l n) hp θ)
      (carrierField_differentiableAt l n (increment_smooth hN J l n) hp θ) i
  rw [hsplit]
  refine (abs_add_le _ _).trans ?_
  have hKN := add_nonneg (dirNorm_nonneg B n p) (mul_nonneg (abs_nonneg (freq l n))
    (norm_nonneg (SelectedInitialization.fullNormal l n (p, 0))))
  linarith [h₁ n l p hp θ i, h₂ n l p hp θ i, mul_le_mul_of_nonneg_left hadd hKN]

/-- **The slow curl of the switch-on coefficient carries the envelope.** There are `C ≥ 0` and
`k` such that, for every band `n`, every label `l` that is active in band `n`, every chart point
`p` of the strip and every lattice copy `κ` for which the torus coordinates of the copy of `p`
lie in the core of the clock window, every component of `slowCurl l n p` is at most `dirNorm`
times the majorant `C εₙ^(1/2) growthₙ(p)ᵏ √(ζ p) P_l n p`. -/
theorem exists_slowCurl_le (B N0 : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ k : ℕ, ∀ (n : ℕ) (l : Index B N0),
      l ∈ (SelectedInitialization.initialCycleState B N0).coefficients.labels n →
      ∀ (p : Point) (κ : TorusInverse.Frequency),
      p ∈ SelectedInitialization.geometry.strip.domain →
      (ResidualOscillation.nativeCopy l n κ p).2 ∈ (SelectedPrimary.clockWindow l.1).core →
      ∀ i : Fin 3, ‖slowCurl l n p i‖ ≤
        dirNorm B n p * WeightedClasses.majorant SelectedInitialization.geometry.strip
          (fun n p ↦ Real.sqrt (SelectedInitialization.geometry.strip.zeta p) *
            SelectedInitialization.envelope l n p) (1 / 2) C k n p := by
  obtain ⟨C₁, hC₁, k₁, hder⟩ := exists_fderiv_switchOn_le B N0
  obtain ⟨C₂, hC₂, k₂, hval⟩ := exists_norm_switchOn_le B N0
  refine ⟨3 * (C₁ + C₂), by positivity, k₁ + k₂, fun n l hl p κ hp hcore i ↦ ?_⟩
  have hd := hder n l hl p κ hp hcore 0
  have hv := hval n l hl p κ hp hcore 0
  have hw0 : 0 ≤ Real.sqrt (SelectedInitialization.geometry.strip.zeta p) *
      SelectedInitialization.envelope l n p :=
    mul_nonneg (Real.sqrt_nonneg _) (SelectedInitialization.envelope_nonneg l n p)
  have hadd := StageOscillation.majorant_add_le SelectedInitialization.geometry.strip
    (fun n p ↦ Real.sqrt (SelectedInitialization.geometry.strip.zeta p) *
      SelectedInitialization.envelope l n p) (1 / 2) hC₁ hC₂ k₁ k₂ n p hw0
  have hm1 := WeightedClasses.majorant_nonneg SelectedInitialization.geometry.strip
    (fun n p ↦ Real.sqrt (SelectedInitialization.geometry.strip.zeta p) *
      SelectedInitialization.envelope l n p) (1 / 2) hC₁ k₁ n p hw0
  have hm2 := WeightedClasses.majorant_nonneg SelectedInitialization.geometry.strip
    (fun n p ↦ Real.sqrt (SelectedInitialization.geometry.strip.zeta p) *
      SelectedInitialization.envelope l n p) (1 / 2) hC₂ k₂ n p hw0
  have hdiff : DifferentiableAt ℝ (switchOn l n) (p, 0) :=
    (switchOn_contDiffAt l n hp 0).differentiableAt (by simp)
  have hcurl := norm_cylindricalCurl_le (fun y : Point × ℝ ↦ y.1.1) (radialDir B n)
    (angularDir B) (axialDir B n) hdiff i
  have hang : ‖angularDir B (p, 0)‖ = 1 := by
    change ‖((0 : Point), (1 : ℝ))‖ = 1
    simp [Prod.norm_def]
  rw [hang, mul_one] at hcurl
  have hr : 0 ≤ ‖radialDir B n (p, 0)‖ + ‖axialDir B n (p, 0)‖ :=
    add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hi : 0 ≤ |p.1|⁻¹ := inv_nonneg.2 (abs_nonneg _)
  have e1 := mul_le_mul_of_nonneg_left hd (add_nonneg hr hi)
  have e2 := mul_le_mul_of_nonneg_left hv hi
  have e3 := mul_le_mul_of_nonneg_left hadd (dirNorm_nonneg B n p)
  have e4 := mul_nonneg hi hm1
  have e5 := mul_nonneg (add_nonneg hr hi) hm2
  change ‖CurlClassBounds.cylindricalCurl (fun y : Point × ℝ ↦ y.1.1) (radialDir B n)
    (angularDir B) (axialDir B n) (switchOn l n) (p, 0) i‖ ≤ _
  unfold dirNorm at e3 ⊢
  unfold WeightedClasses.majorant at e1 e2 e3 e4 e5 ⊢
  linarith [hcurl, e1, e2, e3, e4, e5]

/-! ## The two-angle difference of the chart curl -/

/-- **The two-angle difference of the chart curl sees one label.** Above the geometric
threshold, from the residual band on, at a chart point `p` of the strip in the carrier of a
label `l` that is active in band `n`: the difference of the chart curl of the chart residual of
the stage-`J` state at the angles `ϑ` and `ϑ + δ` is the difference of the chart curl of the
Gaussian error of stage zero plus the difference of the chart curl of the remainder. -/
theorem chartCurl_stageResidual_sub (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0)
    (J : ℕ) {n : ℕ} (hn : SelectedCandidateConstruction.residualBand B N0 ≤ n)
    {l : Index B N0}
    (hl : l ∈ (SelectedInitialization.initialCycleState B N0).coefficients.labels n)
    {p : Point} (hp : p ∈ SelectedInitialization.geometry.strip.domain)
    (hc : p ∈ SelectedInitialization.labelCarrier l n) (ϑ δ : ℝ) (i : Fin 3) :
    chartCurl B n (stageResidual B N0 J n) (p, ϑ) i -
        chartCurl B n (stageResidual B N0 J n) (p, ϑ + δ) i =
      (chartCurl B n ((SelectedInitialization.gaussianBlock l).oscillation n) (p, ϑ) i +
          chartCurl B n (remainder B N0 J l n) (p, ϑ) i) -
        (chartCurl B n ((SelectedInitialization.gaussianBlock l).oscillation n) (p, ϑ + δ) i +
          chartCurl B n (remainder B N0 J l n) (p, ϑ + δ) i) := by
  have hsh : ∀ {F : Point × ℝ → Fin 3 → ℝ},
      (∀ ϑ' j, DifferentiableAt ℝ (fun y ↦ F y j) (p, ϑ')) →
      ∀ j, DifferentiableAt ℝ (fun y : Point × ℝ ↦ F (y.1, y.2 + δ) j) (p, ϑ) :=
    fun {F} hF j ↦ by
      have h := DifferentiableAt.comp (p, ϑ) (g := fun y ↦ F y j)
        (f := fun y : Point × ℝ ↦ (y.1, y.2 + δ)) (hF (ϑ + δ) j)
        (differentiableAt_fst.prodMk (differentiableAt_snd.add_const δ))
      exact h
  have hR := fun ϑ' j ↦ stageResidual_differentiableAt (B := B) hN J hn hp ϑ' j
  have hT := fun ϑ' j ↦ gaussianBlock_differentiableAt l n hp ϑ' j
  have hQ := fun ϑ' j ↦ remainder_differentiableAt hN J l n hp ϑ' j
  have hTQ : ∀ ϑ' j, DifferentiableAt ℝ (fun y ↦
      (fun y j ↦ (SelectedInitialization.gaussianBlock l).oscillation n y j +
        remainder B N0 J l n y j) y j) (p, ϑ') :=
    fun ϑ' j ↦ (hT ϑ' j).add (hQ ϑ' j)
  -- the curl of the two-angle difference of the residual
  have h1 : chartCurl B n (fun y j ↦ stageResidual B N0 J n y j -
        stageResidual B N0 J n (y.1, y.2 + δ) j) (p, ϑ) i =
      chartCurl B n (stageResidual B N0 J n) (p, ϑ) i -
        chartCurl B n (stageResidual B N0 J n) (p, ϑ + δ) i := by
    have h := realCurl_sub (fun y : Point × ℝ ↦ y.1.1) (radialDir B n) (angularDir B)
      (axialDir B n) (a := stageResidual B N0 J n)
      (b := fun y ↦ stageResidual B N0 J n (y.1, y.2 + δ)) (x := (p, ϑ)) (hR ϑ) (hsh hR) i
    have h' := congrFun (chartCurl_shift B n (stageResidual B N0 J n) δ (p, ϑ)) i
    simp only [chartCurl] at h' ⊢
    rw [← h']
    exact h
  -- near the point it is the two-angle difference of the blocks of the label
  have h2 : chartCurl B n (fun y j ↦ stageResidual B N0 J n y j -
        stageResidual B N0 J n (y.1, y.2 + δ) j) (p, ϑ) =
      chartCurl B n (fun y j ↦
        ((SelectedInitialization.gaussianBlock l).oscillation n y j +
          remainder B N0 J l n y j) -
        ((SelectedInitialization.gaussianBlock l).oscillation n (y.1, y.2 + δ) j +
          remainder B N0 J l n (y.1, y.2 + δ) j)) (p, ϑ) := by
    unfold chartCurl
    apply realCurl_congr
    filter_upwards [eventually_stageResidual_sub hN J hl hp hc δ ϑ] with y hy
    funext j
    have e1 := blocks_eq (B := B) (N0 := N0) J l n y j
    have e2 := blocks_eq (B := B) (N0 := N0) J l n (y.1, y.2 + δ) j
    have e3 := hy j
    linarith
  -- the curl of the blocks
  have h3 : chartCurl B n (fun y j ↦
        ((SelectedInitialization.gaussianBlock l).oscillation n y j +
          remainder B N0 J l n y j) -
        ((SelectedInitialization.gaussianBlock l).oscillation n (y.1, y.2 + δ) j +
          remainder B N0 J l n (y.1, y.2 + δ) j)) (p, ϑ) i =
      (chartCurl B n ((SelectedInitialization.gaussianBlock l).oscillation n) (p, ϑ) i +
          chartCurl B n (remainder B N0 J l n) (p, ϑ) i) -
        (chartCurl B n ((SelectedInitialization.gaussianBlock l).oscillation n) (p, ϑ + δ) i +
          chartCurl B n (remainder B N0 J l n) (p, ϑ + δ) i) := by
    have hs := realCurl_sub (fun y : Point × ℝ ↦ y.1.1) (radialDir B n) (angularDir B)
      (axialDir B n)
      (a := fun y j ↦ (SelectedInitialization.gaussianBlock l).oscillation n y j +
        remainder B N0 J l n y j)
      (b := fun y j ↦ (SelectedInitialization.gaussianBlock l).oscillation n (y.1, y.2 + δ) j +
        remainder B N0 J l n (y.1, y.2 + δ) j) (x := (p, ϑ)) (hTQ ϑ) (hsh hTQ) i
    have ha1 := realCurl_add (fun y : Point × ℝ ↦ y.1.1) (radialDir B n) (angularDir B)
      (axialDir B n) (a := (SelectedInitialization.gaussianBlock l).oscillation n)
      (b := remainder B N0 J l n) (x := (p, ϑ)) (hT ϑ) (hQ ϑ) i
    have ha2 := realCurl_add (fun y : Point × ℝ ↦ y.1.1) (radialDir B n) (angularDir B)
      (axialDir B n) (a := (SelectedInitialization.gaussianBlock l).oscillation n)
      (b := remainder B N0 J l n) (x := (p, ϑ + δ)) (hT (ϑ + δ)) (hQ (ϑ + δ)) i
    have hsh2 := congrFun (chartCurl_shift B n
      (fun y j ↦ (SelectedInitialization.gaussianBlock l).oscillation n y j +
        remainder B N0 J l n y j) δ (p, ϑ)) i
    simp only [chartCurl] at hsh2 ⊢
    rw [← ha1, ← ha2, ← hsh2]
    exact hs
  rw [← h1, congrFun h2 i, h3]

/-- **Two angles realize twice the modulus of the main coefficient.** Under the hypotheses of
`chartCurl_stageResidual_sub`, if the chart curl of the remainder is at most `ρ` in modulus at
`(p, ϑ)` for every angle `ϑ`, there are angles `θ`, `θ'` with
`2 ‖Z_i‖ - 2 ρ ≤ chartCurl R_J (p, θ) i - chartCurl R_J (p, θ') i`, `Z = mainCoefficient l n p`. -/
theorem exists_curl_sub_ge (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0)
    (J : ℕ) {n : ℕ} (hn : SelectedCandidateConstruction.residualBand B N0 ≤ n)
    {l : Index B N0}
    (hl : l ∈ (SelectedInitialization.initialCycleState B N0).coefficients.labels n)
    {p : Point} (hp : p ∈ SelectedInitialization.geometry.strip.domain)
    (hc : p ∈ SelectedInitialization.labelCarrier l n) (i : Fin 3) {ρ : ℝ}
    (hρ : ∀ ϑ : ℝ, |chartCurl B n (remainder B N0 J l n) (p, ϑ) i| ≤ ρ) :
    ∃ θ θ' : ℝ, 2 * ‖mainCoefficient l n p i‖ - 2 * ρ ≤
      chartCurl B n (stageResidual B N0 J n) (p, θ) i -
        chartCurl B n (stageResidual B N0 J n) (p, θ') i := by
  obtain ⟨θ, θ', h1, h2⟩ := ResidualOscillation.exists_angles (mainCoefficient l n p i)
    (freq l n * SelectedInitialMean.phase l n p) (SelectedInitialMean.angularMode_ne_zero l n)
  refine ⟨θ, θ', ?_⟩
  have hsub := chartCurl_stageResidual_sub hN J hn hl hp hc θ (θ' - θ) i
  rw [add_sub_cancel] at hsub
  rw [hsub, chartCurl_gaussianBlock_character l n hp θ i,
    chartCurl_gaussianBlock_character l n hp θ' i, h1, h2]
  have r1 := abs_le.1 (hρ θ)
  have r2 := abs_le.1 (hρ θ')
  linarith [r1.1, r2.2]

/-- **The main coefficient from below.** At a good point, for some component `i`,
`|K| ‖nΦ‖ ‖E 0‖ / 2 - ‖slowCurl i‖ ≤ ‖mainCoefficient i‖`, with `E` the Gaussian coefficient of
stage zero, `K` the frequency and `nΦ` the phase normal of the label at angle zero. -/
theorem exists_mainCoefficient_ge {M : ℝ} (hM : 0 < M) {n : ℕ} {l : Index B N0} {p : Point}
    {κ : TorusInverse.Frequency} (hg : GoodPoint B N0 M n l p κ) :
    ∃ i : Fin 3,
      |freq l n| * ‖SelectedInitialization.fullNormal l n (p, 0)‖ *
            ‖gaussianCoefficient l n p 0‖ / 2 - ‖slowCurl l n p i‖ ≤
        ‖mainCoefficient l n p i‖ := by
  have hcross := norm_mul_norm_le_normalCross _ _ (normalDot_switchOn hM hg 0)
  rw [show switchOn l n (p, 0) 0 = gaussianCoefficient l n p 0 from
    congrFun (switchOn_zero l n p) 0] at hcross
  obtain ⟨X, hX⟩ : ∃ X, X = CurlClassBounds.normalCross
      (SelectedInitialization.fullNormal l n (p, 0)) (switchOn l n (p, 0)) := ⟨_, rfl⟩
  rw [← hX] at hcross
  have key (i : Fin 3) :
      |freq l n| * ‖X i‖ - ‖slowCurl l n p i‖ ≤ ‖mainCoefficient l n p i‖ := by
    have h1 : mainCoefficient l n p i - slowCurl l n p i =
        HarmonicCalculus.phaseFactor (freq l n) * X i := by
      rw [hX]
      exact add_sub_cancel_left _ _
    have h2 := norm_sub_le (mainCoefficient l n p i) (slowCurl l n p i)
    rw [h1, norm_mul, show ‖HarmonicCalculus.phaseFactor (freq l n)‖ = |freq l n| by
      simp [HarmonicCalculus.phaseFactor]] at h2
    linarith
  have hK := abs_nonneg (freq l n)
  rcases le_total ‖X 1‖ ‖X 2‖ with h | h
  · have h5 := mul_le_mul_of_nonneg_left (hcross.trans (add_le_add h le_rfl)) hK
    exact ⟨2, le_trans (by linarith) (key 2)⟩
  · have h5 := mul_le_mul_of_nonneg_left (hcross.trans (add_le_add le_rfl h)) hK
    exact ⟨1, le_trans (by linarith) (key 1)⟩

/-- **The chart curl of the residual of every stage oscillates at good points.** Above the
geometric threshold, for every `M > 0` there is `C ≥ 1` such that for every stage `J` there is
`N` such that, for every band `n ≥ N` and every chart point `p`, label `l` and lattice copy `κ`
with `GoodPoint B N0 M n l p κ`, there are two angles `θ`, `θ'` and a component `i` with
`exp (-C n²) ≤ |chartCurl R_J (p, θ) i - chartCurl R_J (p, θ') i|`, where `R_J` is the chart
residual of the stage-`J` state in band `n`. The constant `C` does not depend on the stage; the
threshold `N` may. The torus coordinate of `p` is free: this is a statement on the lifted
chart. Good points with one constant `M` exist in every large band
(`PhysicalOscillation.exists_goodPoint_graph_near`); without them the statement would be empty.
Why it matters: this is the one estimate behind the lower bounds for the curl of the force in
this folder, for the cut sums and for the schedules with gaps (through `exists_curl_ge_near`).
Proof idea: the curl of the switch-on error of one pulse is `Re ((curl E + i K nΦ × E) e^{iKΦ})`;
`i K nΦ × E` is bounded below, the slow curl and the remainder are absorbed in large bands. -/
@[answers force truncation : construction]
theorem exists_goodPoint_curl_oscillation_ge
    (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) {M : ℝ} (hM : 0 < M) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ J : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ (l : Index B N0) (p : Point) (κ : TorusInverse.Frequency),
      GoodPoint B N0 M n l p κ → ∃ (θ θ' : ℝ) (i : Fin 3),
        Real.exp (-(C * (n : ℝ) ^ 2)) ≤
          |chartCurl B n (stageResidual B N0 J n) (p, θ) i -
            chartCurl B n (stageResidual B N0 J n) (p, θ') i| := by
  obtain ⟨c, hc, hnormal⟩ := exists_fullNormal_ge B N0
  obtain ⟨N₁, hN₁⟩ := GaussianError.exists_largeLabel B N0
  obtain ⟨CD, hCD, kD, hdir⟩ := exists_dirNorm_le B
  obtain ⟨C₀, hC₀, k₀, hslow⟩ := exists_slowCurl_le B N0
  have hA := ResidualOscillation.mainConstant_pos (B := B) (N0 := N0) hM
  obtain ⟨A, hAdef⟩ : ∃ A : ℝ, A = ResidualOscillation.mainConstant B N0 M := ⟨_, rfl⟩
  rw [← hAdef] at hA
  have hcA : 0 < c * A / 2 := by positivity
  refine ⟨max 0 (-Real.log (c * A / 2)) + 0 + ResidualOscillation.envelopeRate B N0 + 1, ?_,
    fun J ↦ ?_⟩
  · have h1 : (0 : ℝ) ≤ max 0 (-Real.log (c * A / 2)) := le_max_left _ _
    linarith [ResidualOscillation.envelopeRate_nonneg B N0]
  obtain ⟨C₁, hC₁, k₁, hrem⟩ := exists_remainder_curl_le (B := B) hN J
  have hh := SelectedPrimary.outgoing.data.h_pos
  have hτ₁ : 0 < c * A /
      (4 * (2 * (C₀ * CD * M ^ (k₀ + kD)) + 2 * (C₁ * CD * M ^ (k₁ + kD))) + 1) := by
    positivity
  have hτ₂ : 0 < A / (4 * (2 * (C₁ * M ^ k₁)) + 1) := by positivity
  have hsmall₁ := ChartScales.eventually_slow_power_epsilon_lt SelectedPrimary.h hh
    ((k₀ + k₁ + kD + 1 : ℕ) : ℝ) (1 / 10) _ (by norm_num) hτ₁
  have hsmall₂ := ChartScales.eventually_slow_power_epsilon_lt SelectedPrimary.h hh
    ((k₀ + k₁ + kD + 1 : ℕ) : ℝ) (1 / 10) _ (by norm_num) hτ₂
  obtain ⟨N, hN'⟩ := eventually_atTop.1 (((hsmall₁.and hsmall₂).and (eventually_ge_atTop 1)).and
    (eventually_ge_atTop (max (N₁ + 4) (SelectedCandidateConstruction.residualBand B N0))))
  refine ⟨N, fun n hn l p κ hg ↦ ?_⟩
  obtain ⟨⟨⟨hsm₁, hsm₂⟩, hn1⟩, hnbig⟩ := hN' n hn
  rw [Real.rpow_natCast] at hsm₁ hsm₂
  have hlarge : GaussianError.LargeLabel B N0 l.1 := hN₁ l.1 (by
    have h4 := (ResidualOscillation.active_distance hg.active).1
    have h5 := le_of_max_le_left hnbig
    omega)
  -- the scales of the band
  have hs1 : (1 : ℝ) ≤ ChartScales.S n := by
    unfold ChartScales.S
    exact one_le_pow₀ (by exact_mod_cast hn1)
  have hε := ChartScales.epsilon_pos SelectedPrimary.h n
  have hε1 : ChartScales.epsilon SelectedPrimary.h n ≤ 1 :=
    ChartScales.epsilon_le_one SelectedPrimary.h hh.le n
  have hP := GaussianError.pulseEnvelope_pos (B := B) (N0 := N0) (l.2, l.1)
    (ResidualOscillation.nativeCopy l n κ p).2.2
  -- the main term
  have hE0 : A * ChartScales.epsilon SelectedPrimary.h n ^ (1 / 2 : ℝ) / ChartScales.S n *
        SelectedPrimaryBounds.pulseEnvelope (l.2, l.1)
          (ResidualOscillation.nativeCopy l n κ p).2.2 ≤
      ‖gaussianCoefficient l n p 0‖ := by
    rw [hAdef]
    exact (ResidualOscillation.goodPoint_main_ge hM hn1 hg).trans
      (ResidualOscillation.norm_gaussianCoefficient_ge l n κ hg.core hg.positive hg.cell
        hg.radius hlarge hg.clock)
  have hK0 : 0 < freq l n := SelectedPrimary.chartCoefficients_frequency_pos l.2 l.1 n
  have hKe : 1 ≤ |freq l n| * ChartScales.epsilon SelectedPrimary.h n ^ (1 / 2 : ℝ) := by
    have hrec := (Scaling.reciprocal_frequency_bounds hε hε1).2
    change 1 / freq l n ≤ _ at hrec
    rw [abs_of_pos hK0, ← Real.sqrt_eq_rpow]
    rw [div_le_iff₀ hK0] at hrec
    linarith
  have hcKN : c ≤ |freq l n| * ‖SelectedInitialization.fullNormal l n (p, 0)‖ *
      ChartScales.epsilon SelectedPrimary.h n ^ (1 / 2 : ℝ) := by
    have h1 : c * 1 ≤ ‖SelectedInitialization.fullNormal l n (p, 0)‖ *
        (|freq l n| * ChartScales.epsilon SelectedPrimary.h n ^ (1 / 2 : ℝ)) :=
      mul_le_mul (hnormal M hM n l p κ hg 0) hKe zero_le_one (norm_nonneg _)
    linarith
  -- the two angles and the three error terms
  obtain ⟨i, hi⟩ := exists_mainCoefficient_ge hM hg
  obtain ⟨θ, θ', hθ⟩ := exists_curl_sub_ge hN J (le_of_max_le_right hnbig) hg.active hg.strip
    hg.carrier i (fun ϑ ↦ hrem n l hg.active p hg.strip ϑ i)
  refine ⟨θ, θ', i, le_trans ?_ (le_abs_self _)⟩
  have hm0 := ResidualOscillation.goodPoint_majorant_le_of_order hM 0 hg hC₀ k₀
  rw [add_zero, Real.rpow_zero, mul_one] at hm0
  have hexp : Real.exp (-((max 0 (-Real.log (c * A / 2)) + 0 +
        ResidualOscillation.envelopeRate B N0 + 1) * (n : ℝ) ^ 2)) ≤
      c * A / 2 * 1 / ChartScales.S n *
        SelectedPrimaryBounds.pulseEnvelope (l.2, l.1)
          (ResidualOscillation.nativeCopy l n κ p).2.2 :=
    exp_neg_le_mul_div_mul hs1 (exp_le_const hcA hs1) (by simp)
      (ResidualOscillation.exp_neg_le_pulseEnvelope (l.2, l.1) hn1
        (ResidualOscillation.active_distance hg.active).2 hg.clock)
  rw [mul_one] at hexp
  -- the main term absorbs the slow curl and the remainder; `exp (-C n²)` is below what is left
  exact hexp.trans (curl_absorption hs1 hε hε1 hP.le hA.le hM.le (dirNorm_nonneg B n p)
    (mul_nonneg (abs_nonneg _) (norm_nonneg _)) hC₀ hC₁ hCD hE0 hcKN hm0
    (ResidualOscillation.goodPoint_majorant_le_of_order hM (1 / 10) hg hC₁ k₁)
    ((hdir n p hg.strip).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (SelectedInitialization.geometry.strip.growth_nonneg n p) hg.growth kD) hCD))
    hsm₁ hsm₂ hi (hslow n l hg.active p κ hg.strip hg.core i) hθ)

end NavierStokes.ForceCurl
