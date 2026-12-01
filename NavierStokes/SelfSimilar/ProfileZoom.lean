/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import NavierStokes.Quantitative.ForceClass
import NavierStokes.SelfSimilar.Zoom

/-!
# One physical profile near the singular point: expansion, zoom limit and axial derivative

## Motivation

Question `zoom` (Hou's fifth question), thought experiment `zoom` of the site. The axial
velocity, the angular velocity and the stream factor of the base flow of the forced
Navier–Stokes blowup are, up to a constant factor, physical profiles: a power `q^b` of the
similarity scale `q` times a cut series (5.34). What is one physical profile to leading order
where `q ≤ 1`, what does the zoom at the length `√(1 - t)` see of it as `t ↑ 1`, and how large
is its derivative along the axis? This file answers the three questions for every family of
smooth coefficients with an admissible schedule; `NavierStokes/SelfSimilar/BaseZoom.lean` applies
the answers to the base flow.

## The idea

Write `τ = 1 - t`, `D = 1/2 - h`, and let `q`, `X = r² / (2 q)`, `η` be the similarity
variables (4.1) of a point `(t, x)`, with `r² / 2 = radialEnergy x`. A physical profile is
`P_b = q^b · S (q, X, η)`, with `S` the cut series (5.34) of coefficients `f₀, f₁, …`, which
are functions of `(X, η)` (`SlowBorelBase.physicalProfile`, `SlowBorelBase.slowSum`).

Let the coefficients be smooth and the schedule admissible on the rectangle `0 ≤ X ≤ κ`,
`|η| ≤ 1`. There the cut series differs from its coefficient of order zero by at most
`C q^(2h)`, for `0 < q ≤ 1` (`SlowBorelBase.normalized_correction_bound` at the order zero).
So `P_b` is `q^b f₀ (X, η)` up to a correction of size at most `C q^(b + 2h)`.

At the zoomed point `(1 - τ, √τ • y)` one has `τ = q (1 - η²)`, `X = Y (1 - η²)` with
`Y = r_y² / 2` (`inner_zoom`), and `|η| ≤ R τ^h` when `‖y‖ ≤ R` and `τ` is small
(`exists_zoom_scale`, from `zoom_similarity`). So for `0 ≤ b ≤ 2` the factor
`τ^b q^(-b) = (1 - η²)^b` differs from `1`, and the similarity point from `(Y, 0)`, by at most
a multiple of `τ^h`. The coefficient of order zero is smooth, so Lipschitz on the rectangle.
Together: `|τ^b P_(-b) - f₀ (Y, 0)| ≤ C τ^h`.

For the derivative in `z` the chain rule uses the derivatives `q_z`, `X_z`, `η_z` of
Lemma 4.1. On the rectangle each of `q_z / q`, `X_z`, `η_z` is in absolute value at most a
multiple of `q^(-D)`, and the derivatives `q ∂_q S`, `∂_X S`, `∂_η S` of the cut series are
bounded for `0 < q ≤ 1` (`SlowBorelBase.normalized_correction_bound` at the order one). So
`|∂_z P_b| ≤ C q^(b - D)`: a derivative in `z` costs `q^(-D)`.

## Main results

The names are in the namespace `NavierStokes.SelfSimilar.BaseZoom`, the namespace of
`NavierStokes/SelfSimilar/BaseZoom.lean`, which imports this file. No statement has a flow in
its hypotheses. Where coefficients appear, they are a family `f₀, f₁, …` of smooth functions of
`(X, η)`, with a schedule that is admissible (`SlowBorelBase.AdmissibleScales`) on the set
named. `S` is the cut series, and `P_b` is `SlowBorelBase.physicalProfile a h b f` at the
profile point `(t, r²/2, x₂)` of `(t, x)`.

* **general lemma** `exists_physicalProfile_expansion`, `exists_physicalProfile_zoom`,
  `exists_partialZ_physicalProfile_le`: for every family of smooth coefficients with an
  admissible schedule and `0 < h < 1/2`, the three estimates for a physical profile `q^b ·`
  (cut series) on the rectangle `0 ≤ X ≤ κ`. The expansion: there is `C > 0` with
  `|P_b - q^b f₀ (X, η)| ≤ C q^(b + 2h)` for every power `b`, every `t < 1` and every `x` with
  `q ≤ 1` and `r²/2 ≤ κ q`. The zoom limit: for `κ ≥ 0`, `0 ≤ b ≤ 2` and every `R` there are
  `C, τ₀ > 0` with `|τ^b P_(-b) - f₀ (r_y²/2, 0)| ≤ C τ^h` at the point `(1 - τ, √τ • y)`, for
  `0 < τ ≤ τ₀`, `‖y‖ ≤ R` and `r_y²/2 ≤ κ`. The axial derivative: for `κ ≥ 0` and every power
  `b` there is `C > 0` with `|∂_z P_b| ≤ C q^(b - D)`, `D = 1/2 - h`, at every profile point
  with `t < 1`, `q ≤ 1` and `(X, η)` in the rectangle.
* **general lemma** `exists_abs_slowSum_sub_le`: for `h > 0`, smooth coefficients and a schedule
  that is admissible on a compact set `K` of points `(X, η)`, there is `C > 0` with
  `|S (q, X, η) - f₀ (X, η)| ≤ C q^(2h)` for `0 < q ≤ 1` and `(X, η) ∈ K`.
* **general lemma** `exists_norm_fderiv_slowSum_le`: under the same hypotheses there is `C > 0`
  such that the derivative of `(s, X, η) ↦ S (q s, X, η)` at `(1, X, η)` has norm at most `C`,
  for `0 < q ≤ 1` and `(X, η) ∈ K`. So `q ∂_q S`, `∂_X S` and `∂_η S` are bounded there.
* **general lemma** `inner_zoom`: for `0 < h < 1/2`, every `τ > 0` and every `y ∈ ℝ³`, at the
  point `(1 - τ, √τ • y)` the similarity variables satisfy `τ = q (1 - η²)` and
  `X = (r_y²/2) (1 - η²)`.
* **general lemma** `exists_zoom_scale`: for `0 < h < 1/2` and every `R` there is `τ₀ > 0`,
  `τ₀ ≤ 1/2`, such that for `0 < τ ≤ τ₀`: `|R| τ^h ≤ 1/2`, and at the point `(1 - τ, √τ • y)` of
  every `y` with `‖y‖ ≤ R`, `τ ≤ q ≤ 2 τ` and `|η| ≤ |R| τ^h`.
* **general lemma** `exists_lt_radialEnergy_zoom`: for `0 < h < 1/2`, `0 < X₀ < κ` and every
  `R` there is `τ₁ > 0` such that for `0 < τ ≤ τ₁` the point `(1 - τ, √τ • y)` of every `y`
  with `‖y‖ ≤ R` and `r_y²/2 ≥ κ` has `X > X₀`.
* **general lemma** `norm_smul_sub_le_of_components`: for vectors `u`, `V`, `y` of `ℝ³` and
  real numbers with `u 0 = -s y₀ (Z/2) - s y₁ Ω`, `u 1 = -s y₁ (Z/2) + s y₀ Ω`,
  `V 0 = -Ω₀ y₁`, `V 1 = Ω₀ y₀` and `T s = T'`: if `|y₀|, |y₁| ≤ R`, `|T' Z| ≤ E_r`,
  `|T' Ω - Ω₀| ≤ E_s` and `|T u 2 - V 2| ≤ E_a`, then `‖T • u - V‖ ≤ R E_r + 2 R E_s + E_a`.

## Relations

* Uses `SlowBorelBase.normalized_correction_bound` (the orders zero and one),
  `SimilarityCoordinates.tau_coordinate_identity`, `ForceClass.norm_le_abs_add`, and
  `zoom_similarity` of `NavierStokes/SelfSimilar/Zoom.lean`.
* Inside the file: `exists_physicalProfile_expansion` is `exists_abs_slowSum_sub_le` at the
  similarity point of `(t, x)`, which lies in the rectangle by `inner_mem_innerBox`.
  `exists_physicalProfile_zoom` joins `exists_abs_slowSum_sub_le`, `inner_zoom`,
  `exists_zoom_scale` and `exists_lipschitz_of_contDiff`. `exists_partialZ_physicalProfile_le`
  uses `exists_abs_slowSum_sub_le` and `exists_norm_fderiv_slowSum_le`. `exists_zoom_scale` and
  `exists_lt_radialEnergy_zoom` are consequences of `zoom_similarity`.
* Supporting lemmas: `one_sub_rpow_le` (for `0 < u ≤ 1` and `0 ≤ b ≤ 2`:
  `0 ≤ 1 - u^b ≤ 2 (1 - u)`), `exists_lipschitz_of_contDiff` (a map of class `Cⁿ`, `n ≠ 0`,
  between real normed spaces is Lipschitz on every compact convex set) and
  `inner_mem_innerBox` (for `0 < h < 1/2`, `t < 1` and `r²/2 ≤ κ q` the similarity point of
  `(t, x)` lies in the rectangle `0 ≤ X ≤ κ`, `|η| ≤ 1`).
* Used by `NavierStokes/SelfSimilar/BaseZoom.lean` (module
  `NavierStokes.SelfSimilar.BaseZoom`), which continues this file. There
  `exists_axial_expansion` and `exists_swirl_expansion` use `exists_physicalProfile_expansion`;
  `exists_axial_zoom` uses `exists_physicalProfile_zoom`; `exists_radial_le` uses
  `exists_partialZ_physicalProfile_le` and `inner_mem_innerBox`; `exists_norm_zoom_sub_le` uses
  `exists_physicalProfile_zoom`, `exists_partialZ_physicalProfile_le`, `exists_zoom_scale`,
  `inner_mem_innerBox` and `norm_smul_sub_le_of_components`; `exists_norm_zoom_fields_core`
  uses `exists_zoom_scale`, and `exists_norm_zoom_fields_collar` uses
  `exists_lt_radialEnergy_zoom`.
* Used by `NavierStokes/SelfSimilar/AnisotropicZoom.lean`: `exists_physicalProfile_scale` uses
  `exists_abs_slowSum_sub_le`; `exists_axial_dilate` and `exists_swirl_dilate` use
  `inner_mem_innerBox`; `exists_norm_dilate_sub_le` uses `exists_partialZ_physicalProfile_le`,
  `inner_mem_innerBox` and `norm_smul_sub_le_of_components`.

## What stays open

* This file has no statement about a flow. The velocity of the base flow and the velocity of
  the construction are treated in `NavierStokes/SelfSimilar/BaseZoom.lean`.
* The estimates hold on a rectangle `0 ≤ X ≤ κ` on which the schedule is admissible. Nothing
  is said beyond it.
* The zoom limit is proved for the powers `0 ≤ b ≤ 2` only, and its rate `τ^h` is not claimed
  to be sharp. For the derivative in `z` only the bound is proved, no leading term. No other
  derivative of a physical profile is estimated. All constants `C`, `τ₀`, `τ₁` are existential.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The similarity variables (4.1) and Lemma 4.1; Section 5: the cut series (5.34) and the
  comparison (5.42) of Proposition 5.5.
-/

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace NavierStokes.SelfSimilar.BaseZoom

open ProblemStatement AxisymmetricFields

/-! ## Real-variable lemmas -/

/-- For `0 < u ≤ 1` and `0 ≤ b ≤ 2`: `0 ≤ 1 - u^b ≤ 2 (1 - u)`. -/
theorem one_sub_rpow_le {u b : ℝ} (hu : 0 < u) (hu1 : u ≤ 1) (hb : 0 ≤ b) (hb2 : b ≤ 2) :
    0 ≤ 1 - u ^ b ∧ 1 - u ^ b ≤ 2 * (1 - u) := by
  have h1 : u ^ b ≤ 1 := Real.rpow_le_one hu.le hu1 hb
  have h2 : u ^ (2 : ℝ) ≤ u ^ b := Real.rpow_le_rpow_of_exponent_ge hu hu1 hb2
  rw [Real.rpow_two] at h2
  exact ⟨by linarith, by nlinarith [sq_nonneg (1 - u)]⟩

/-- **A map of class `C¹` is Lipschitz on a compact convex set.** If `g` is `Cⁿ` with `n ≠ 0` and
`s` is compact and convex, there is `K ≥ 0` with `‖g x - g y‖ ≤ K ‖x - y‖` for `x, y ∈ s`. -/
theorem exists_lipschitz_of_contDiff {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {g : E → G} {n : WithTop ℕ∞}
    (hg : ContDiff ℝ n g) (hn : n ≠ 0) {s : Set E} (hs : IsCompact s) (hc : Convex ℝ s) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ s, ∀ y ∈ s, ‖g x - g y‖ ≤ K * ‖x - y‖ := by
  obtain ⟨K, hK⟩ := hs.exists_bound_of_continuousOn (hg.continuous_fderiv hn).continuousOn
  refine ⟨max K 0, le_max_right _ _, fun x hx y hy ↦ ?_⟩
  exact hc.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (fun z _ ↦ (hg.differentiable hn).differentiableAt)
    (fun z hz ↦ (hK z hz).trans (le_max_left _ _)) hy hx

/-- **The zoom estimate for one profile.** Let `g` be `K`-Lipschitz and bounded by `M` on the box
`0 ≤ X ≤ κ`, `|η| ≤ 1`. Let `0 < τ ≤ 1/2`, `q > 0` and `η` satisfy `τ = q (1 - η²)` and
`|η| ≤ L τ^h ≤ 1/2`, let `0 ≤ Y ≤ κ`, and let `S` differ from `g (Y (1 - η²), η)` by at most
`C₁ q^(2h)`. Then, for `0 < h ≤ 1/2` and `0 ≤ b ≤ 2`,

`|τ^b q^(-b) S - g (Y, 0)| ≤ (2 C₁ + (2 M + K (κ + 1)) L) τ^h`.

The hypothesis on `S` is assumed only when `q ≤ 1` and the point `(Y (1 - η²), η)` is in the
box; both follow from the other hypotheses. -/
private theorem abs_zoom_sub_le {g : ℝ × ℝ → ℝ} {κ K M C₁ L h b : ℝ} (hh : 0 < h) (hh1 : h ≤ 1 / 2)
    (hb : 0 ≤ b) (hb2 : b ≤ 2) (hK : 0 ≤ K) (hC₁ : 0 ≤ C₁)
    (hlip : ∀ w ∈ SlowBorelBase.innerBox 0 κ, ∀ w' ∈ SlowBorelBase.innerBox 0 κ,
      |g w - g w'| ≤ K * ‖w - w'‖)
    (hM : ∀ w ∈ SlowBorelBase.innerBox 0 κ, |g w| ≤ M)
    {τ q η Y S : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1 / 2) (hq : 0 < q) (hτq : τ = q * (1 - η ^ 2))
    (hη : |η| ≤ L * τ ^ h) (hL : L * τ ^ h ≤ 1 / 2) (hY : 0 ≤ Y) (hYκ : Y ≤ κ)
    (hS : q ≤ 1 → (Y * (1 - η ^ 2), η) ∈ SlowBorelBase.innerBox 0 κ →
      |S - g (Y * (1 - η ^ 2), η)| ≤ C₁ * q ^ (2 * h)) :
    |τ ^ b * (q ^ (-b) * S) - g (Y, 0)| ≤ (2 * C₁ + (2 * M + K * (κ + 1)) * L) * τ ^ h := by
  have hηa : 0 ≤ |η| := abs_nonneg η
  have hη1 : |η| ≤ 1 / 2 := hη.trans hL
  have hη2 : η ^ 2 ≤ |η| := by
    have h1 : |η| * |η| ≤ |η| * 1 := mul_le_mul_of_nonneg_left (by linarith) hηa
    rw [← sq_abs, sq]
    linarith
  have hη4 : η ^ 2 ≤ 1 / 4 := by
    have h1 : |η| * |η| ≤ 1 / 2 * (1 / 2) := mul_le_mul hη1 hη1 hηa (by norm_num)
    rw [← sq_abs, sq]
    linarith
  have hκ0 : 0 ≤ κ := hY.trans hYκ
  -- `u = 1 - η²` lies in `[3/4, 1]`, so `q ≤ 2 τ ≤ 1`
  set u : ℝ := 1 - η ^ 2 with hu
  have hu0 : 0 < u := by linarith
  have hu1 : u ≤ 1 := by linarith [sq_nonneg η]
  have hq2 : q ≤ 2 * τ := by
    have h1 : 0 ≤ q * (2 * u - 1) := mul_nonneg hq.le (by linarith)
    linarith
  have hq1 : q ≤ 1 := by linarith
  have hpow : τ ^ b * q ^ (-b) = u ^ b := by
    rw [hτq, Real.mul_rpow hq.le hu0.le, mul_right_comm, ← Real.rpow_add hq, add_neg_cancel,
      Real.rpow_zero, one_mul]
  obtain ⟨hub0, hub⟩ := one_sub_rpow_le hu0 hu1 hb hb2
  have hw : (Y * u, η) ∈ SlowBorelBase.innerBox 0 κ :=
    ⟨⟨mul_nonneg hY hu0.le, (mul_le_of_le_one_right hY hu1).trans hYκ⟩,
      abs_le.1 (hη1.trans (by norm_num))⟩
  have hw0 : (Y, (0 : ℝ)) ∈ SlowBorelBase.innerBox 0 κ :=
    ⟨⟨hY, hYκ⟩, by norm_num, by norm_num⟩
  have hdist : ‖((Y * u, η) : ℝ × ℝ) - (Y, 0)‖ ≤ (κ + 1) * |η| := by
    have h1 : Y * u - Y = -(Y * η ^ 2) := by
      rw [hu]
      ring
    have h2 : Y * η ^ 2 ≤ κ * |η| := mul_le_mul hYκ hη2 (sq_nonneg η) hκ0
    have h3 : 0 ≤ κ * |η| := mul_nonneg hκ0 hηa
    rw [Prod.mk_sub_mk, Prod.norm_mk, Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, h1, abs_neg,
      abs_of_nonneg (mul_nonneg hY (sq_nonneg η))]
    exact max_le (by linarith) (by linarith)
  have hqh : q ^ (2 * h) ≤ 2 * τ ^ h := by
    have h1 : q ^ (2 * h) ≤ (2 * τ) ^ (2 * h) := Real.rpow_le_rpow hq.le hq2 (by linarith)
    have h2 : (2 : ℝ) ^ (2 * h) ≤ 2 := by
      have h4 := Real.rpow_le_rpow_of_exponent_le (x := 2) (by norm_num)
        (show 2 * h ≤ 1 by linarith)
      rwa [Real.rpow_one] at h4
    have h3 : τ ^ (2 * h) ≤ τ ^ h :=
      Real.rpow_le_rpow_of_exponent_ge hτ (by linarith) (by linarith)
    rw [Real.mul_rpow (by norm_num) hτ.le] at h1
    exact h1.trans (mul_le_mul h2 h3 (Real.rpow_nonneg hτ.le _) (by norm_num))
  have hgM := hM _ hw
  have hM0 : 0 ≤ M := (abs_nonneg _).trans hgM
  have hSb := hS hq1 hw
  -- three errors: the cut series, the factor `u^b`, and the move of the point to `η = 0`
  have ha : |u ^ b * (S - g (Y * u, η))| ≤ C₁ * (2 * τ ^ h) := by
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hu0.le _)]
    calc u ^ b * |S - g (Y * u, η)| ≤ 1 * (C₁ * q ^ (2 * h)) :=
          mul_le_mul (by linarith) hSb (abs_nonneg _) zero_le_one
      _ ≤ C₁ * (2 * τ ^ h) := by
          rw [one_mul]
          exact mul_le_mul_of_nonneg_left hqh hC₁
  have hb' : |(u ^ b - 1) * g (Y * u, η)| ≤ 2 * M * (L * τ ^ h) := by
    have h1 : 1 - u ≤ L * τ ^ h := by
      rw [hu]
      linarith
    have h2 : (1 - u ^ b) * |g (Y * u, η)| ≤ 2 * (1 - u) * M :=
      mul_le_mul hub hgM (abs_nonneg _) (by linarith)
    have h3 := mul_le_mul_of_nonneg_right h1 hM0
    rw [abs_mul, abs_sub_comm, abs_of_nonneg hub0]
    linarith
  have hc : |g (Y * u, η) - g (Y, 0)| ≤ K * ((κ + 1) * (L * τ ^ h)) :=
    (hlip _ hw _ hw0).trans (mul_le_mul_of_nonneg_left
      (hdist.trans (mul_le_mul_of_nonneg_left hη (by linarith))) hK)
  have hsplit : τ ^ b * (q ^ (-b) * S) - g (Y, 0) =
      u ^ b * (S - g (Y * u, η)) + (u ^ b - 1) * g (Y * u, η) +
        (g (Y * u, η) - g (Y, 0)) := by
    rw [← mul_assoc, hpow]
    ring
  rw [hsplit]
  calc |u ^ b * (S - g (Y * u, η)) + (u ^ b - 1) * g (Y * u, η) + (g (Y * u, η) - g (Y, 0))|
      ≤ |u ^ b * (S - g (Y * u, η))| + |(u ^ b - 1) * g (Y * u, η)| +
          |g (Y * u, η) - g (Y, 0)| := abs_add_three _ _ _
    _ ≤ C₁ * (2 * τ ^ h) + 2 * M * (L * τ ^ h) + K * ((κ + 1) * (L * τ ^ h)) :=
        add_le_add (add_le_add ha hb') hc
    _ = (2 * C₁ + (2 * M + K * (κ + 1)) * L) * τ ^ h := by ring

/-- **The chain rule in the axial direction, bounded.** Let `q > 0`, `0 < h < 1/2`,
`0 ≤ X ≤ κ` and `|η| ≤ 1`, and write `q_z`, `X_z`, `η_z` for the axial derivatives
`CoordinateAlgebra.qAxial`, `xAxial`, `etaAxial` of the similarity variables. If `|G| ≤ M` and
`|T| ≤ B ‖(q_z / q, X_z, η_z)‖` with `B ≥ 0`, then for every power `b`

`|q_z b q^(b - 1) G + q^b T| ≤ (2 |b| M + B (2 + 2 κ)) / (1 - 2h) · q^(b - D)`, `D = 1/2 - h`.

The left side is the axial derivative of `q^b G` when `T` is the derivative of `G` along
`(q_z, X_z, η_z)`. -/
private theorem abs_axial_chain_le {q η X κ h b G T B M : ℝ} (hq : 0 < q) (hh : 0 < h)
    (hh1 : h < 1 / 2) (hX : 0 ≤ X) (hXκ : X ≤ κ) (hη : |η| ≤ 1) (hB : 0 ≤ B) (hG : |G| ≤ M)
    (hT : |T| ≤ B * ‖(CoordinateAlgebra.qAxial q h η / q,
      (CoordinateAlgebra.xAxial q h η X, CoordinateAlgebra.etaAxial q h η))‖) :
    |CoordinateAlgebra.qAxial q h η * b * q ^ (b - 1) * G + q ^ b * T| ≤
      (2 * |b| * M + B * (2 + 2 * κ)) / (1 - 2 * h) * q ^ (b - CoordinateAlgebra.D h) := by
  have he : 0 < q ^ CoordinateAlgebra.D h := Real.rpow_pos_of_pos hq _
  have hηa : 0 ≤ |η| := abs_nonneg η
  have hη2 : η ^ 2 ≤ 1 := by
    have h1 : |η| * |η| ≤ 1 * 1 := mul_le_mul hη hη hηa zero_le_one
    rw [← sq_abs, sq]
    linarith
  have hl : 0 < 1 - 2 * h := by linarith
  -- the denominator `N = q^D L` of the axial derivatives is at least `q^D (1 - 2h)`
  have hL : 1 - 2 * h ≤ CoordinateAlgebra.L h η := by
    have h1 : h * η ^ 2 ≤ h * 1 := mul_le_mul_of_nonneg_left hη2 hh.le
    unfold CoordinateAlgebra.L
    linarith
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = q ^ CoordinateAlgebra.D h * CoordinateAlgebra.L h η := ⟨_, rfl⟩
  have hNl : q ^ CoordinateAlgebra.D h * (1 - 2 * h) ≤ N := by
    rw [hN]
    exact mul_le_mul_of_nonneg_left hL he.le
  have hN0 : 0 < N := (mul_pos he hl).trans_le hNl
  have hκ : 0 ≤ κ := hX.trans hXκ
  have hM : 0 ≤ M := (abs_nonneg G).trans hG
  have hqb : 0 < q ^ b := Real.rpow_pos_of_pos hq _
  have hqA : CoordinateAlgebra.qAxial q h η = 2 * η * q / N := by
    unfold CoordinateAlgebra.qAxial
    rw [hN]
  have hxA : CoordinateAlgebra.xAxial q h η X = -2 * η * X / N := by
    unfold CoordinateAlgebra.xAxial
    rw [hN]
  have hηA : CoordinateAlgebra.etaAxial q h η = (1 - η ^ 2) / N := by
    unfold CoordinateAlgebra.etaAxial CoordinateAlgebra.d
    rw [hN]
  have hqq : q * q⁻¹ = 1 := mul_inv_cancel₀ hq.ne'
  have h1 : |CoordinateAlgebra.qAxial q h η / q| ≤ (2 + 2 * κ) / N := by
    have h4 : CoordinateAlgebra.qAxial q h η / q = 2 * η / N := by
      rw [hqA]
      calc 2 * η * q / N / q = 2 * η / N * (q * q⁻¹) := by ring
        _ = 2 * η / N := by rw [hqq, mul_one]
    rw [h4, abs_div, abs_of_pos hN0, abs_mul, abs_two]
    exact div_le_div_of_nonneg_right (by linarith) hN0.le
  have h2 : |CoordinateAlgebra.xAxial q h η X| ≤ (2 + 2 * κ) / N := by
    have h4 : |η| * X ≤ 1 * κ := mul_le_mul hη hXκ hX zero_le_one
    rw [hxA, abs_div, abs_of_pos hN0, abs_mul, abs_mul, abs_neg, abs_two, abs_of_nonneg hX]
    exact div_le_div_of_nonneg_right (by linarith) hN0.le
  have h3 : |CoordinateAlgebra.etaAxial q h η| ≤ (2 + 2 * κ) / N := by
    rw [hηA, abs_div, abs_of_pos hN0, abs_of_nonneg (by linarith)]
    exact div_le_div_of_nonneg_right (by linarith [sq_nonneg η]) hN0.le
  have hdir : ‖(CoordinateAlgebra.qAxial q h η / q,
      (CoordinateAlgebra.xAxial q h η X, CoordinateAlgebra.etaAxial q h η))‖ ≤
      (2 + 2 * κ) / N := by
    rw [Prod.norm_mk, Prod.norm_mk, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
    exact max_le h1 (max_le h2 h3)
  have hT' : |T| ≤ B * ((2 + 2 * κ) / N) := hT.trans (mul_le_mul_of_nonneg_left hdir hB)
  have hr : 0 ≤ q ^ b / N := div_nonneg hqb.le hN0.le
  -- each of the two terms is at most a multiple of `q^b / N`
  have ht1 : CoordinateAlgebra.qAxial q h η * b * q ^ (b - 1) * G =
      2 * η * b * G * (q ^ b / N) := by
    rw [hqA, Real.rpow_sub_one hq.ne']
    calc 2 * η * q / N * b * (q ^ b / q) * G
        = 2 * η * b * G * (q ^ b / N) * (q * q⁻¹) := by ring
      _ = 2 * η * b * G * (q ^ b / N) := by rw [hqq, mul_one]
  have e1 : |2 * η * b * G * (q ^ b / N)| ≤ 2 * |b| * M * (q ^ b / N) := by
    have hA : |η| * |G| ≤ 1 * M := mul_le_mul hη hG (abs_nonneg G) zero_le_one
    have hB' : 0 ≤ 2 * |b| * (q ^ b / N) :=
      mul_nonneg (mul_nonneg zero_le_two (abs_nonneg b)) hr
    calc |2 * η * b * G * (q ^ b / N)| = 2 * |b| * (q ^ b / N) * (|η| * |G|) := by
          rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_two, abs_of_nonneg hr]
          ring
      _ ≤ 2 * |b| * (q ^ b / N) * (1 * M) := mul_le_mul_of_nonneg_left hA hB'
      _ = 2 * |b| * M * (q ^ b / N) := by ring
  have e2 : |q ^ b * T| ≤ B * (2 + 2 * κ) * (q ^ b / N) := by
    rw [abs_mul, abs_of_pos hqb]
    calc q ^ b * |T| ≤ q ^ b * (B * ((2 + 2 * κ) / N)) :=
          mul_le_mul_of_nonneg_left hT' hqb.le
      _ = B * (2 + 2 * κ) * (q ^ b / N) := by ring
  have e3 : q ^ b / N ≤ q ^ (b - CoordinateAlgebra.D h) / (1 - 2 * h) := by
    rw [Real.rpow_sub hq, div_div]
    exact div_le_div_of_nonneg_left hqb.le (mul_pos he hl) hNl
  have hsum : 0 ≤ 2 * |b| * M + B * (2 + 2 * κ) :=
    add_nonneg (mul_nonneg (mul_nonneg zero_le_two (abs_nonneg b)) hM)
      (mul_nonneg hB (by linarith))
  rw [ht1]
  calc |2 * η * b * G * (q ^ b / N) + q ^ b * T|
      ≤ |2 * η * b * G * (q ^ b / N)| + |q ^ b * T| := abs_add_le _ _
    _ ≤ 2 * |b| * M * (q ^ b / N) + B * (2 + 2 * κ) * (q ^ b / N) := add_le_add e1 e2
    _ = (2 * |b| * M + B * (2 + 2 * κ)) * (q ^ b / N) := by ring
    _ ≤ (2 * |b| * M + B * (2 + 2 * κ)) *
          (q ^ (b - CoordinateAlgebra.D h) / (1 - 2 * h)) :=
        mul_le_mul_of_nonneg_left e3 hsum
    _ = (2 * |b| * M + B * (2 + 2 * κ)) / (1 - 2 * h) *
          q ^ (b - CoordinateAlgebra.D h) := by ring

/-- **A vector from its components.** Let `u`, `V`, `y` be vectors of `ℝ³` with
`u 0 = -s y₀ (Z/2) - s y₁ Ω`, `u 1 = -s y₁ (Z/2) + s y₀ Ω`, `V 0 = -Ω₀ y₁`, `V 1 = Ω₀ y₀`, and
let `T s = T'`. If `|y₀|, |y₁| ≤ R`, `|T' Z| ≤ E_r`, `|T' Ω - Ω₀| ≤ E_s` and
`|T u 2 - V 2| ≤ E_a`, then `‖T • u - V‖ ≤ R E_r + 2 R E_s + E_a`. -/
theorem norm_smul_sub_le_of_components {u V y : ℝ^3} {T T' s Z Ω Ω₀ R Er Es Ea : ℝ}
    (hu0 : u 0 = -(s * y 0 * (Z / 2)) - s * y 1 * Ω)
    (hu1 : u 1 = -(s * y 1 * (Z / 2)) + s * y 0 * Ω) (hTs : T * s = T')
    (hV0 : V 0 = -(Ω₀ * y 1)) (hV1 : V 1 = Ω₀ * y 0) (hy0 : |y 0| ≤ R) (hy1 : |y 1| ≤ R)
    (hZ : |T' * Z| ≤ Er) (hΩ : |T' * Ω - Ω₀| ≤ Es) (ha : |T * u 2 - V 2| ≤ Ea) :
    ‖T • u - V‖ ≤ R * Er + 2 * R * Es + Ea := by
  have hR : 0 ≤ R := (abs_nonneg _).trans hy0
  have e0 : (T • u - V) 0 = -(y 0 * (T' * Z) / 2) + -(y 1 * (T' * Ω - Ω₀)) := by
    rw [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hu0, hV0]
    linear_combination (-(y 0 * Z / 2 + y 1 * Ω)) * hTs
  have e1 : (T • u - V) 1 = -(y 1 * (T' * Z) / 2) + y 0 * (T' * Ω - Ω₀) := by
    rw [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hu1, hV1]
    linear_combination (-(y 1 * Z / 2) + y 0 * Ω) * hTs
  have e2 : (T • u - V) 2 = T * u 2 - V 2 := by
    rw [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  have a0 : |y 0| * |T' * Z| ≤ R * Er := mul_le_mul hy0 hZ (abs_nonneg _) hR
  have a0' : |y 1| * |T' * Z| ≤ R * Er := mul_le_mul hy1 hZ (abs_nonneg _) hR
  have a1 : |y 1| * |T' * Ω - Ω₀| ≤ R * Es := mul_le_mul hy1 hΩ (abs_nonneg _) hR
  have a1' : |y 0| * |T' * Ω - Ω₀| ≤ R * Es := mul_le_mul hy0 hΩ (abs_nonneg _) hR
  have b0 : |(T • u - V) 0| ≤ R * Er / 2 + R * Es := by
    rw [e0]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg, abs_neg, abs_div, abs_mul (y 0), abs_mul (y 1), abs_two]
    linarith
  have b1 : |(T • u - V) 1| ≤ R * Er / 2 + R * Es := by
    rw [e1]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg, abs_div, abs_mul (y 1), abs_mul (y 0), abs_two]
    linarith
  have b2 : |(T • u - V) 2| ≤ Ea := by
    rw [e2]
    exact ha
  have hn := ForceClass.norm_le_abs_add (T • u - V)
  linarith

/-! ## The cut series and its leading coefficient -/

/-- **The cut series minus its leading coefficient.** For an admissible schedule on a compact set
`K` of similarity points and smooth coefficients, the cut series (5.34) differs from its
coefficient of order zero by at most `C q^(2h)`, for `0 < q ≤ 1` and `w ∈ K`. This is the case of
order zero of `SlowBorelBase.normalized_correction_bound`, without the blown-up jet. -/
theorem exists_abs_slowSum_sub_le {a : ℕ → ℕ} {h : ℝ} (hh : 0 < h)
    {f : ℕ → SlowBorelBase.Inner → ℝ} (hf : ∀ j, ContDiff ℝ ∞ (f j))
    {K : Set SlowBorelBase.Inner} (hK : IsCompact K)
    (ha : SlowBorelBase.AdmissibleScales h f K a) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℝ, 0 < q → q ≤ 1 → ∀ w ∈ K,
      |SlowBorelBase.slowSum a h f (q, w) - f 0 w| ≤ C * q ^ (2 * h) := by
  obtain ⟨C, hC, hCb⟩ := SlowBorelBase.normalized_correction_bound hh hf hK ha 0
  refine ⟨C, hC, fun q hq hq1 w hw ↦ ?_⟩
  have hcorr := hCb q hq hq1 w hw
  simpa only [SlowBorelBase.blownJet, norm_iteratedFDeriv_zero, Function.comp_apply,
    SlowBorelBase.scaleMap_apply, mul_one, Real.norm_eq_abs] using hcorr

/-- **The first derivative of the cut series in the blown-up variables is bounded.** For an
admissible schedule on a compact set `K` of similarity points and smooth coefficients there is
`C > 0` such that for `0 < q ≤ 1` and `w ∈ K` the derivative of
`(s, X, η) ↦ (cut series) (q s, X, η)` at `(1, w)` has norm at most `C`. This is the order one of
`SlowBorelBase.normalized_correction_bound` together with the derivative of the coefficient of
order zero on `K`. -/
theorem exists_norm_fderiv_slowSum_le {a : ℕ → ℕ} {h : ℝ} (hh : 0 < h)
    {f : ℕ → SlowBorelBase.Inner → ℝ} (hf : ∀ j, ContDiff ℝ ∞ (f j))
    {K : Set SlowBorelBase.Inner} (hK : IsCompact K)
    (ha : SlowBorelBase.AdmissibleScales h f K a) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℝ, 0 < q → q ≤ 1 → ∀ w ∈ K,
      ‖fderiv ℝ (SlowBorelBase.slowSum a h f ∘ SlowBorelBase.scaleMap q) (1, w)‖ ≤ C := by
  obtain ⟨C, hC, hCb⟩ := SlowBorelBase.normalized_correction_bound hh hf hK ha 1
  have hΦ : ContDiff ℝ ∞ (fun y : SlowBorelBase.Chart ↦ f 0 y.2) := (hf 0).comp contDiff_snd
  obtain ⟨M, hM⟩ := ((isCompact_singleton (x := (1 : ℝ))).prod hK).exists_bound_of_continuousOn
    (hΦ.continuous_fderiv (by simp)).continuousOn
  refine ⟨C + max M 0, add_pos_of_pos_of_nonneg hC (le_max_right _ _),
    fun q hq hq1 w hw ↦ ?_⟩
  have hb := hCb q hq hq1 w hw
  simp only [SlowBorelBase.blownJet] at hb
  rw [norm_iteratedFDeriv_one] at hb
  have hS : DifferentiableAt ℝ (SlowBorelBase.slowSum a h f ∘ SlowBorelBase.scaleMap q)
      (1, w) := by
    have h1 : ContDiffAt ℝ ∞ (SlowBorelBase.slowSum a h f) (SlowBorelBase.scaleMap q (1, w)) :=
      SlowBorelBase.slowSum_smoothAt ha.strictMono hf h (by simpa using hq)
    exact (h1.differentiableAt (by simp)).comp _ (SlowBorelBase.scaleMap q).differentiableAt
  have hΦd : DifferentiableAt ℝ (fun y : SlowBorelBase.Chart ↦ f 0 y.2) (1, w) :=
    (hΦ.differentiable (by simp)).differentiableAt
  have he : (fun y ↦ SlowBorelBase.slowSum a h f y - f 0 y.2) ∘ SlowBorelBase.scaleMap q =
      fun y ↦ (SlowBorelBase.slowSum a h f ∘ SlowBorelBase.scaleMap q) y - f 0 y.2 := rfl
  rw [he, fderiv_fun_sub hS hΦd] at hb
  have hM' := hM (1, w) ⟨rfl, hw⟩
  have h3 := norm_le_insert'
    (fderiv ℝ (SlowBorelBase.slowSum a h f ∘ SlowBorelBase.scaleMap q) (1, w))
    (fderiv ℝ (fun y : SlowBorelBase.Chart ↦ f 0 y.2) (1, w))
  have h4 : C * q ^ (2 * h) ≤ C * 1 :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_one hq.le hq1 (by linarith)) hC.le
  linarith [le_max_left M 0]

/-! ## The similarity point of a space-time point -/

section Coordinates

variable {h : ℝ}

/-- **The similarity point lies in the inner box.** For `0 < h < 1/2`, `t < 1` and a point `x`
with `r²/2 ≤ κ q`, the similarity point `(X, η)` of `(t, x)` satisfies `0 ≤ X ≤ κ` and
`-1 ≤ η ≤ 1`. -/
theorem inner_mem_innerBox (hh : 0 < h) (hh1 : h < 1 / 2) {t : ℝ} (ht : t < 1) {x : ℝ^3}
    {κ : ℝ} (hrad : radialEnergy x ≤ κ * PhysicalWaveSum.physicalQ h (t, x)) :
    SimilarityProfile.inner h (profilePoint t x) ∈ SlowBorelBase.innerBox 0 κ := by
  have hqpos : 0 < PhysicalWaveSum.physicalQ h (t, x) :=
    PhysicalWaveSum.physicalQ_pos hh hh1 (w := (t, x)) ht
  have hη : SimilarityProfile.eta h (profilePoint t x) ^ 2 < 1 :=
    SimilarityProfile.eta_sq_lt_one hh hh1 (p := profilePoint t x) ht
  exact ⟨⟨div_nonneg (radialEnergy_nonneg x) hqpos.le, (div_le_iff₀ hqpos).2 hrad⟩,
    abs_le.1 ((sq_le_one_iff_abs_le_one _).1 hη.le)⟩

/-- **The similarity point of a zoomed point.** For `0 < h < 1/2`, `τ > 0` and `y ∈ ℝ³`, at the
time `1 - τ` and the point `√τ • y` the similarity variables satisfy `τ = q (1 - η²)` (the second
relation of (4.1)) and `X = (r_y²/2) (1 - η²)`, where `r_y²/2 = radialEnergy y`. The bounds
`τ ≤ q` and `|η| ≤ R τ^h` for `‖y‖ ≤ R` are `SelfSimilar.zoom_similarity`. -/
theorem inner_zoom (hh : 0 < h) (hh1 : h < 1 / 2) {τ : ℝ} (hτ : 0 < τ) (y : ℝ^3) :
    τ = PhysicalWaveSum.physicalQ h (1 - τ, τ ^ (1 / 2 : ℝ) • y) *
        (1 - SimilarityProfile.eta h (profilePoint (1 - τ) (τ ^ (1 / 2 : ℝ) • y)) ^ 2) ∧
      SimilarityProfile.inner h (profilePoint (1 - τ) (τ ^ (1 / 2 : ℝ) • y)) =
        (radialEnergy y *
            (1 - SimilarityProfile.eta h (profilePoint (1 - τ) (τ ^ (1 / 2 : ℝ) • y)) ^ 2),
          SimilarityProfile.eta h (profilePoint (1 - τ) (τ ^ (1 / 2 : ℝ) • y))) := by
  have hqpos : 0 < PhysicalWaveSum.physicalQ h (1 - τ, τ ^ (1 / 2 : ℝ) • y) :=
    PhysicalWaveSum.physicalQ_pos hh hh1 (w := (1 - τ, τ ^ (1 / 2 : ℝ) • y))
      (show 1 - τ < 1 by linarith)
  have h1 : 1 - (1 - τ) = PhysicalWaveSum.physicalQ h (1 - τ, τ ^ (1 / 2 : ℝ) • y) *
      (1 - SimilarityProfile.eta h (profilePoint (1 - τ) (τ ^ (1 / 2 : ℝ) • y)) ^ 2) :=
    SimilarityCoordinates.tau_coordinate_identity (a := 2 * h) (by linarith) (by linarith)
      (p := (1 - (1 - τ), (τ ^ (1 / 2 : ℝ) • y) 2)) (by linarith)
  rw [sub_sub_cancel] at h1
  have hX : radialEnergy (τ ^ (1 / 2 : ℝ) • y) /
      PhysicalWaveSum.physicalQ h (1 - τ, τ ^ (1 / 2 : ℝ) • y) = radialEnergy y *
        (1 - SimilarityProfile.eta h (profilePoint (1 - τ) (τ ^ (1 / 2 : ℝ) • y)) ^ 2) := by
    have hpow : (τ ^ (1 / 2 : ℝ)) ^ 2 = τ := by
      rw [← Real.sqrt_eq_rpow, Real.sq_sqrt hτ.le]
    rw [LeiRen.HeatExterior.radialEnergy_smul, hpow, div_eq_iff hqpos.ne']
    linear_combination radialEnergy y * h1
  exact ⟨h1, Prod.ext hX rfl⟩

/-- **The scales at a zoomed point.** For `0 < h < 1/2` and every `R` there is `τ₀ > 0`,
`τ₀ ≤ 1/2`, such that for `0 < τ ≤ τ₀`: `|R| τ^h ≤ 1/2`, and for every `y` with `‖y‖ ≤ R`, at
the point `(1 - τ, √τ • y)`, `τ ≤ q ≤ 2 τ` and `|η| ≤ |R| τ^h`. The bounds for `q` and `η` are
`SelfSimilar.zoom_similarity` with `η₀ = |R| τ^h`. -/
theorem exists_zoom_scale (hh : 0 < h) (hh1 : h < 1 / 2) (R : ℝ) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ τ₀ ≤ 1 / 2 ∧ ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ → |R| * τ ^ h ≤ 1 / 2 ∧
      ∀ y : ℝ^3, ‖y‖ ≤ R →
        τ ≤ PhysicalWaveSum.physicalQ h (1 - τ, τ ^ (1 / 2 : ℝ) • y) ∧
        PhysicalWaveSum.physicalQ h (1 - τ, τ ^ (1 / 2 : ℝ) • y) ≤ 2 * τ ∧
        |SimilarityProfile.eta h (profilePoint (1 - τ) (τ ^ (1 / 2 : ℝ) • y))| ≤
          |R| * τ ^ h := by
  have hc0 : 0 < 1 / (2 * (|R| + 1)) := by positivity
  refine ⟨min (1 / 2) ((1 / (2 * (|R| + 1))) ^ (1 / h)),
    lt_min (by norm_num) (Real.rpow_pos_of_pos hc0 _), min_le_left _ _, fun τ hτ hτ₀ ↦ ?_⟩
  have hτh : τ ^ h ≤ 1 / (2 * (|R| + 1)) := by
    have h1 : τ ^ h ≤ ((1 / (2 * (|R| + 1))) ^ (1 / h)) ^ h :=
      Real.rpow_le_rpow hτ.le (hτ₀.trans (min_le_right _ _)) hh.le
    rwa [← Real.rpow_mul hc0.le, one_div_mul_cancel hh.ne', Real.rpow_one] at h1
  have hL : |R| * τ ^ h ≤ 1 / 2 := by
    refine (mul_le_mul_of_nonneg_left hτh (abs_nonneg R)).trans ?_
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    linarith [abs_nonneg R]
  refine ⟨hL, fun y hy ↦ ?_⟩
  obtain ⟨hq1, hq2, hη⟩ := zoom_similarity hh hh1 (abs_nonneg R)
    (lt_of_le_of_lt hL (by norm_num)) hτ le_rfl (hy.trans (le_abs_self R))
  have h0 : 0 ≤ |R| * τ ^ h := mul_nonneg (abs_nonneg R) (Real.rpow_nonneg hτ.le _)
  have hsq : (|R| * τ ^ h) ^ 2 ≤ 1 / 2 := by
    have h1 : |R| * τ ^ h * (|R| * τ ^ h) ≤ 1 / 2 * (1 / 2) :=
      mul_le_mul hL hL h0 (by norm_num)
    rw [sq]
    linarith
  exact ⟨hq1, hq2.trans (CriticalNorms.div_one_sub_sq_le hτ.le hsq), hη⟩

/-- **Beyond a radius in the zoom, beyond it in the similarity variable.** Let `0 < h < 1/2`
and `0 < X₀ < κ`. For every `R` there is `τ₁ > 0` such that for `0 < τ ≤ τ₁` and every `y` with
`‖y‖ ≤ R` and `r_y²/2 ≥ κ`, the point `x = √τ • y` at the time `1 - τ` satisfies
`X₀ q < r²/2`, that is `X > X₀`. (The similarity scale satisfies `q ≤ τ / (1 - η₀²)` with
`η₀² = (1 - X₀/κ) / 2`, by `SelfSimilar.zoom_similarity`.) -/
theorem exists_lt_radialEnergy_zoom (hh : 0 < h) (hh1 : h < 1 / 2) {X₀ κ : ℝ} (hX₀ : 0 < X₀)
    (hκ : X₀ < κ) (R : ℝ) :
    ∃ τ₁ : ℝ, 0 < τ₁ ∧ ∀ τ : ℝ, 0 < τ → τ ≤ τ₁ → ∀ y : ℝ^3, ‖y‖ ≤ R → κ ≤ radialEnergy y →
      X₀ * PhysicalWaveSum.physicalQ h (1 - τ, τ ^ (1 / 2 : ℝ) • y) <
        radialEnergy (τ ^ (1 / 2 : ℝ) • y) := by
  have hκ0 : 0 < κ := hX₀.trans hκ
  have hXκ : X₀ / κ < 1 := (div_lt_one hκ0).2 hκ
  have hXκ0 : 0 < X₀ / κ := div_pos hX₀ hκ0
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = (1 - X₀ / κ) / 2 := ⟨_, rfl⟩
  have hm0 : 0 < m := by
    rw [hm]
    linarith
  have hm1 : m < 1 / 2 := by
    rw [hm]
    linarith
  have hη₀sq : Real.sqrt m ^ 2 = m := Real.sq_sqrt hm0.le
  have hη₀0 : 0 < Real.sqrt m := Real.sqrt_pos.2 hm0
  have hη₀1 : Real.sqrt m < 1 := by
    rw [Real.sqrt_lt' one_pos]
    linarith
  have hR'0 : 0 < |R| + 1 := by positivity
  have hbase : 0 < Real.sqrt m / (|R| + 1) := div_pos hη₀0 hR'0
  refine ⟨(Real.sqrt m / (|R| + 1)) ^ (1 / h), Real.rpow_pos_of_pos hbase _,
    fun τ hτ hττ₁ y hy hyκ ↦ ?_⟩
  have hτh : (|R| + 1) * τ ^ h ≤ Real.sqrt m := by
    have h1 : τ ^ h ≤ ((Real.sqrt m / (|R| + 1)) ^ (1 / h)) ^ h :=
      Real.rpow_le_rpow hτ.le hττ₁ hh.le
    rw [← Real.rpow_mul hbase.le, one_div_mul_cancel hh.ne', Real.rpow_one] at h1
    calc (|R| + 1) * τ ^ h ≤ (|R| + 1) * (Real.sqrt m / (|R| + 1)) :=
          mul_le_mul_of_nonneg_left h1 hR'0.le
      _ = Real.sqrt m := mul_div_cancel₀ _ hR'0.ne'
  -- with `η₀ = √m`, the similarity scale of the zoomed point is at most `τ / (1 - η₀²)`
  obtain ⟨-, hq, -⟩ := zoom_similarity hh hh1 hR'0.le hη₀1 hτ hτh
    (hy.trans ((le_abs_self R).trans (by linarith)))
  have hre : radialEnergy (τ ^ (1 / 2 : ℝ) • y) = τ * radialEnergy y := by
    have hpow : (τ ^ (1 / 2 : ℝ)) ^ 2 = τ := by
      rw [← Real.sqrt_eq_rpow, Real.sq_sqrt hτ.le]
    rw [LeiRen.HeatExterior.radialEnergy_smul, hpow]
  have hden : 0 < 1 - Real.sqrt m ^ 2 := by
    rw [hη₀sq]
    linarith
  have hlt : X₀ / (1 - Real.sqrt m ^ 2) < κ := by
    rw [div_lt_iff₀ hden, hη₀sq, hm]
    have h2 : κ * (X₀ / κ) = X₀ := mul_div_cancel₀ _ hκ0.ne'
    have h3 : κ * (1 - (1 - X₀ / κ) / 2) = (κ + κ * (X₀ / κ)) / 2 := by ring
    rw [h3, h2]
    linarith
  rw [hre]
  calc X₀ * PhysicalWaveSum.physicalQ h (1 - τ, τ ^ (1 / 2 : ℝ) • y)
      ≤ X₀ * (τ / (1 - Real.sqrt m ^ 2)) := mul_le_mul_of_nonneg_left hq hX₀.le
    _ = τ * (X₀ / (1 - Real.sqrt m ^ 2)) := by ring
    _ < τ * κ := mul_lt_mul_of_pos_left hlt hτ
    _ ≤ τ * radialEnergy y := mul_le_mul_of_nonneg_left hyκ hτ.le

end Coordinates

/-! ## Physical profiles: the expansion and the zoom limit -/

section Profiles

variable {a : ℕ → ℕ} {h κ : ℝ} {f : ℕ → SlowBorelBase.Inner → ℝ}

/-- **A physical profile, to leading order.** Let `0 < h < 1/2`, let the coefficients `f j` be
smooth and the schedule admissible on the box `0 ≤ X ≤ κ`, `|η| ≤ 1`. There is `C > 0` such
that for every power `b`, every `t < 1` and every `x` with `q ≤ 1` and `r²/2 ≤ κ q`, the
physical profile `q^b · (cut series)` of `SlowBorelBase.physicalProfile` satisfies

`|physicalProfile a h b f (t, r²/2, x 2) - q^b f₀ (X, η)| ≤ C q^(b + 2h)`. -/
theorem exists_physicalProfile_expansion (hh : 0 < h) (hh1 : h < 1 / 2)
    (hf : ∀ j, ContDiff ℝ ∞ (f j))
    (ha : SlowBorelBase.AdmissibleScales h f (SlowBorelBase.innerBox 0 κ) a) :
    ∃ C : ℝ, 0 < C ∧ ∀ b t : ℝ, t < 1 → ∀ x : ℝ^3,
      PhysicalWaveSum.physicalQ h (t, x) ≤ 1 →
      radialEnergy x ≤ κ * PhysicalWaveSum.physicalQ h (t, x) →
      |SlowBorelBase.physicalProfile a h b f (profilePoint t x) -
          PhysicalWaveSum.physicalQ h (t, x) ^ b *
            f 0 (SimilarityProfile.inner h (profilePoint t x))| ≤
        C * PhysicalWaveSum.physicalQ h (t, x) ^ (b + 2 * h) := by
  obtain ⟨C, hC, hCb⟩ := exists_abs_slowSum_sub_le hh hf
    (SlowBorelBase.innerBox_isCompact 0 κ) ha
  refine ⟨C, hC, fun b t ht x hq1 hrad ↦ ?_⟩
  have hqpos : 0 < PhysicalWaveSum.physicalQ h (t, x) :=
    PhysicalWaveSum.physicalQ_pos hh hh1 (w := (t, x)) ht
  have hcorr := hCb _ hqpos hq1 _ (inner_mem_innerBox hh hh1 ht hrad)
  have hprof : SlowBorelBase.physicalProfile a h b f (profilePoint t x) =
      PhysicalWaveSum.physicalQ h (t, x) ^ b *
        SlowBorelBase.slowSum a h f (PhysicalWaveSum.physicalQ h (t, x),
          SimilarityProfile.inner h (profilePoint t x)) := rfl
  rw [hprof, ← mul_sub, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hqpos _),
    Real.rpow_add hqpos, ← mul_assoc, mul_comm C, mul_assoc]
  exact mul_le_mul_of_nonneg_left hcorr (Real.rpow_nonneg hqpos.le _)

/-- **The zoom limit of a physical profile.** Let `0 < h < 1/2`, `κ ≥ 0`, let the coefficients
`f j` be smooth and the schedule admissible on the box `0 ≤ X ≤ κ`, `|η| ≤ 1`, and let
`0 ≤ b ≤ 2`. For every `R` there are `C, τ₀ > 0`, `τ₀ ≤ 1/2`, such that for `0 < τ ≤ τ₀` and
every `y ∈ ℝ³` with `‖y‖ ≤ R` and `r_y²/2 ≤ κ`,

`|τ^b · physicalProfile a h (-b) f (1 - τ, τ r_y²/2, √τ y 2) - f₀ (r_y²/2, 0)| ≤ C τ^h`.

The argument of the profile is the profile point of `(1 - τ, √τ • y)`. -/
theorem exists_physicalProfile_zoom (hh : 0 < h) (hh1 : h < 1 / 2) (hκ : 0 ≤ κ)
    (hf : ∀ j, ContDiff ℝ ∞ (f j))
    (ha : SlowBorelBase.AdmissibleScales h f (SlowBorelBase.innerBox 0 κ) a) {b : ℝ}
    (hb : 0 ≤ b) (hb2 : b ≤ 2) (R : ℝ) :
    ∃ C τ₀ : ℝ, 0 < C ∧ 0 < τ₀ ∧ τ₀ ≤ 1 / 2 ∧ ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ → ∀ y : ℝ^3,
      ‖y‖ ≤ R → radialEnergy y ≤ κ →
      |τ ^ b * SlowBorelBase.physicalProfile a h (-b) f
          (profilePoint (1 - τ) (τ ^ (1 / 2 : ℝ) • y)) - f 0 (radialEnergy y, 0)| ≤
        C * τ ^ h := by
  obtain ⟨C₁, hC₁, hCb⟩ := exists_abs_slowSum_sub_le hh hf
    (SlowBorelBase.innerBox_isCompact 0 κ) ha
  obtain ⟨K, hK, hlip⟩ := exists_lipschitz_of_contDiff (hf 0) (by simp)
    (SlowBorelBase.innerBox_isCompact 0 κ) ((convex_Icc 0 κ).prod (convex_Icc (-1) 1))
  obtain ⟨M, hM⟩ := (SlowBorelBase.innerBox_isCompact 0 κ).exists_bound_of_continuousOn
    (hf 0).continuous.continuousOn
  have hrest : 0 ≤ (2 * max M 0 + K * (κ + 1)) * |R| :=
    mul_nonneg (add_nonneg (mul_nonneg zero_le_two (le_max_right _ _))
      (mul_nonneg hK (by linarith))) (abs_nonneg R)
  obtain ⟨τ₀, hτ₀, hτ₀1, hscale⟩ := exists_zoom_scale hh hh1 R
  refine ⟨2 * C₁ + (2 * max M 0 + K * (κ + 1)) * |R|, τ₀, by linarith, hτ₀, hτ₀1,
    fun τ hτ hττ₀ y hy hY ↦ ?_⟩
  obtain ⟨hL, hsc⟩ := hscale τ hτ hττ₀
  obtain ⟨hqτ, -, hη⟩ := hsc y hy
  have hτ1 : τ ≤ 1 / 2 := hττ₀.trans hτ₀1
  have hqpos : 0 < PhysicalWaveSum.physicalQ h (1 - τ, τ ^ (1 / 2 : ℝ) • y) :=
    hτ.trans_le hqτ
  obtain ⟨hτq, hinner⟩ := inner_zoom hh hh1 hτ y
  have hprof : SlowBorelBase.physicalProfile a h (-b) f
      (profilePoint (1 - τ) (τ ^ (1 / 2 : ℝ) • y)) =
      PhysicalWaveSum.physicalQ h (1 - τ, τ ^ (1 / 2 : ℝ) • y) ^ (-b) *
        SlowBorelBase.slowSum a h f (PhysicalWaveSum.physicalQ h (1 - τ, τ ^ (1 / 2 : ℝ) • y),
          (radialEnergy y *
            (1 - SimilarityProfile.eta h (profilePoint (1 - τ) (τ ^ (1 / 2 : ℝ) • y)) ^ 2),
          SimilarityProfile.eta h (profilePoint (1 - τ) (τ ^ (1 / 2 : ℝ) • y)))) := by
    rw [← hinner]
    rfl
  rw [hprof]
  exact abs_zoom_sub_le hh hh1.le hb hb2 hK hC₁.le
    (fun w hw w' hw' ↦ by simpa only [Real.norm_eq_abs] using hlip w hw w' hw')
    (fun w hw ↦ ((Real.norm_eq_abs _).symm.le.trans (hM w hw)).trans (le_max_left _ _))
    hτ hτ1 hqpos hτq hη hL (radialEnergy_nonneg y) hY
    (fun hq1 hw ↦ hCb _ hqpos hq1 _ hw)

/-- **The axial derivative of a physical profile.** Let `0 < h < 1/2`, `κ ≥ 0`, let the
coefficients `f j` be smooth and the schedule admissible on the box `0 ≤ X ≤ κ`, `|η| ≤ 1`. For
every power `b` there is `C > 0` such that at every profile point `p = (t, s, z)` with `t < 1`,
`q ≤ 1` and similarity point in the box,

`|∂_z (physicalProfile a h b f) (p)| ≤ C q^(b - D)`, `D = 1/2 - h`.

One derivative in `z` costs the factor `q^(-D)`, not `q^(-1)`: the proof is the chain rule with
the axial derivatives `q_z`, `X_z`, `η_z` of Lemma 4.1 and the bound for the first blown-up
derivative of the cut series. -/
theorem exists_partialZ_physicalProfile_le (hh : 0 < h) (hh1 : h < 1 / 2) (hκ : 0 ≤ κ)
    (hf : ∀ j, ContDiff ℝ ∞ (f j))
    (ha : SlowBorelBase.AdmissibleScales h f (SlowBorelBase.innerBox 0 κ) a) (b : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ p : SlowBorelBase.Chart, p.1 < 1 → SimilarityProfile.q h p ≤ 1 →
      SimilarityProfile.inner h p ∈ SlowBorelBase.innerBox 0 κ →
      |partialZ (SlowBorelBase.physicalProfile a h b f) p| ≤
        C * SimilarityProfile.q h p ^ (b - CoordinateAlgebra.D h) := by
  obtain ⟨C₁, hC₁, hCb⟩ := exists_abs_slowSum_sub_le hh hf
    (SlowBorelBase.innerBox_isCompact 0 κ) ha
  obtain ⟨B₁, hB₁, hBb⟩ := exists_norm_fderiv_slowSum_le hh hf
    (SlowBorelBase.innerBox_isCompact 0 κ) ha
  obtain ⟨M, hM⟩ := (SlowBorelBase.innerBox_isCompact 0 κ).exists_bound_of_continuousOn
    (hf 0).continuous.continuousOn
  have hl : 0 < 1 - 2 * h := by linarith
  have hnum : 0 < 2 * |b| * (max M 0 + C₁) + B₁ * (2 + 2 * κ) := by
    have h1 : 0 ≤ 2 * |b| * (max M 0 + C₁) :=
      mul_nonneg (mul_nonneg zero_le_two (abs_nonneg b))
        (add_nonneg (le_max_right _ _) hC₁.le)
    have h2 : 0 < B₁ * (2 + 2 * κ) := mul_pos hB₁ (by linarith)
    linarith
  refine ⟨_, div_pos hnum hl, fun p hp hq1 hw ↦ ?_⟩
  have hq : 0 < SimilarityProfile.q h p := SimilarityProfile.q_pos hh hh1 hp
  have hXI : SimilarityProfile.X h p ∈ Icc 0 κ := hw.1
  have hηI : SimilarityProfile.eta h p ∈ Icc (-1 : ℝ) 1 := hw.2
  have hG : DifferentiableAt ℝ (SlowBorelBase.slowSum a h f)
      (SimilarityProfile.q h p, SimilarityProfile.inner h p) :=
    (SlowBorelBase.slowSum_smoothAt ha.strictMono hf h
      (y := (SimilarityProfile.q h p, SimilarityProfile.inner h p)) hq).differentiableAt
      (by simp)
  -- the derivative in `z`, by the chain rule
  have hdX : HasDerivAt (fun z ↦ SimilarityProfile.X h (p.1, (p.2.1, z)))
      (CoordinateAlgebra.xAxial (SimilarityProfile.q h p) h (SimilarityProfile.eta h p)
        (SimilarityProfile.X h p)) p.2.2 := by
    simpa only [SimilarityProfile.q, SimilarityProfile.eta, SimilarityProfile.X,
      CoordinateAlgebra.xAxial, CoordinateAlgebra.L, SimilarityCoordinates.coordinateX,
      SimilarityProfile.D_eq] using
      SimilarityCoordinates.coordinateX_hasDerivAt_z (a := 2 * h)
        (s := p.2.1) (τ := 1 - p.1) (z := p.2.2) (by linarith) (by linarith) (sub_pos.mpr hp)
  have hdq := SimilarityProfile.q_hasDerivAt_z hh hh1 hp
  have hc := hG.hasFDerivAt.comp_hasDerivAt p.2.2
    (hdq.prodMk (hdX.prodMk (SimilarityProfile.eta_hasDerivAt_z hh hh1 hp)))
  have hm := (hdq.rpow_const (p := b) (Or.inl hq.ne')).mul hc
  have hH : DifferentiableAt ℝ (SlowBorelBase.physicalProfile a h b f) p :=
    (SlowBorelBase.physicalProfile_smoothAt ha.strictMono hh hh1 hf b hp).differentiableAt
      (by simp)
  have hz := hH.hasFDerivAt.comp_hasDerivAt p.2.2
    ((hasDerivAt_const p.2.2 p.1).prodMk
      ((hasDerivAt_const p.2.2 p.2.1).prodMk (hasDerivAt_id p.2.2)))
  have hval : partialZ (SlowBorelBase.physicalProfile a h b f) p =
      CoordinateAlgebra.qAxial (SimilarityProfile.q h p) h (SimilarityProfile.eta h p) * b *
          SimilarityProfile.q h p ^ (b - 1) *
          SlowBorelBase.slowSum a h f (SimilarityProfile.q h p, SimilarityProfile.inner h p) +
        SimilarityProfile.q h p ^ b *
          fderiv ℝ (SlowBorelBase.slowSum a h f)
            (SimilarityProfile.q h p, SimilarityProfile.inner h p)
            (CoordinateAlgebra.qAxial (SimilarityProfile.q h p) h (SimilarityProfile.eta h p),
              (CoordinateAlgebra.xAxial (SimilarityProfile.q h p) h (SimilarityProfile.eta h p)
                (SimilarityProfile.X h p),
              CoordinateAlgebra.etaAxial (SimilarityProfile.q h p) h
                (SimilarityProfile.eta h p))) :=
    hz.unique hm
  -- the cut series is bounded
  have hGb : |SlowBorelBase.slowSum a h f
      (SimilarityProfile.q h p, SimilarityProfile.inner h p)| ≤ max M 0 + C₁ := by
    have h1 := hCb _ hq hq1 _ hw
    have h2 : |f 0 (SimilarityProfile.inner h p)| ≤ M := by
      simpa only [Real.norm_eq_abs] using hM _ hw
    have h3 : C₁ * SimilarityProfile.q h p ^ (2 * h) ≤ C₁ * 1 :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_one hq.le hq1 (by linarith)) hC₁.le
    have h4 := abs_sub_abs_le_abs_sub
      (SlowBorelBase.slowSum a h f (SimilarityProfile.q h p, SimilarityProfile.inner h p))
      (f 0 (SimilarityProfile.inner h p))
    linarith [le_max_left M 0]
  -- its derivative along the axial direction, through the blown-up variables
  have hsm : SlowBorelBase.scaleMap (SimilarityProfile.q h p) (1, SimilarityProfile.inner h p) =
      (SimilarityProfile.q h p, SimilarityProfile.inner h p) := by
    simp only [SlowBorelBase.scaleMap_apply, mul_one]
  have hG' : DifferentiableAt ℝ (SlowBorelBase.slowSum a h f)
      (SlowBorelBase.scaleMap (SimilarityProfile.q h p) (1, SimilarityProfile.inner h p)) := by
    rw [hsm]
    exact hG
  have hcomp := (hG'.hasFDerivAt.comp (1, SimilarityProfile.inner h p)
    (SlowBorelBase.scaleMap (SimilarityProfile.q h p)).hasFDerivAt).fderiv
  rw [hsm] at hcomp
  have hdir : ((CoordinateAlgebra.qAxial (SimilarityProfile.q h p) h (SimilarityProfile.eta h p),
      (CoordinateAlgebra.xAxial (SimilarityProfile.q h p) h (SimilarityProfile.eta h p)
        (SimilarityProfile.X h p),
      CoordinateAlgebra.etaAxial (SimilarityProfile.q h p) h (SimilarityProfile.eta h p))) :
        SlowBorelBase.Chart) =
      SlowBorelBase.scaleMap (SimilarityProfile.q h p)
        (CoordinateAlgebra.qAxial (SimilarityProfile.q h p) h (SimilarityProfile.eta h p) /
            SimilarityProfile.q h p,
          (CoordinateAlgebra.xAxial (SimilarityProfile.q h p) h (SimilarityProfile.eta h p)
            (SimilarityProfile.X h p),
          CoordinateAlgebra.etaAxial (SimilarityProfile.q h p) h (SimilarityProfile.eta h p))) := by
    simp only [SlowBorelBase.scaleMap_apply]
    rw [mul_comm, div_mul_cancel₀ _ hq.ne']
  have hTb : |fderiv ℝ (SlowBorelBase.slowSum a h f)
      (SimilarityProfile.q h p, SimilarityProfile.inner h p)
      (CoordinateAlgebra.qAxial (SimilarityProfile.q h p) h (SimilarityProfile.eta h p),
        (CoordinateAlgebra.xAxial (SimilarityProfile.q h p) h (SimilarityProfile.eta h p)
          (SimilarityProfile.X h p),
        CoordinateAlgebra.etaAxial (SimilarityProfile.q h p) h (SimilarityProfile.eta h p)))| ≤
      B₁ * ‖(CoordinateAlgebra.qAxial (SimilarityProfile.q h p) h (SimilarityProfile.eta h p) /
            SimilarityProfile.q h p,
          (CoordinateAlgebra.xAxial (SimilarityProfile.q h p) h (SimilarityProfile.eta h p)
            (SimilarityProfile.X h p),
          CoordinateAlgebra.etaAxial (SimilarityProfile.q h p) h
            (SimilarityProfile.eta h p)))‖ := by
    rw [hdir, ← ContinuousLinearMap.comp_apply, ← hcomp, ← Real.norm_eq_abs]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hBb _ hq hq1 _ hw) (norm_nonneg _))
  rw [hval]
  exact abs_axial_chain_le hq hh hh1 hXI.1 hXI.2 (abs_le.2 hηI) hB₁.le hGb hTb

end Profiles

end NavierStokes.SelfSimilar.BaseZoom
