/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Questions.NavierStokes

/-!
# Scalar differential inequalities for the regularity estimates

## Motivation

Which facts about real functions on an interval `[a, T]` turn a differential inequality for the
Dirichlet energy of a flow into a bound for it? This module collects them. It uses nothing of the
Navier–Stokes equations. The results that use it answer question `force` (Hou's second question;
thought experiment `force-size`): the necessary bounds for the force of every flow of Theorem 1.1
in `NavierStokes.Regularity.ForceBound`. They also answer a part of question `zoom` (Hou's fifth
question): how fast the Dirichlet energy of such a flow grows before the singular time.

## The idea

The main lemma is a bootstrap for `y' ≤ A y⁴ + b`. As long as `y ≤ 2 C`, the quartic term is at
most `A (2 C)³ y`, which is linear in `y`. Integrating gives `y(t) ≤ C + 8 A C³ ∫ₐᵗ y`, because
`y(a) + ∫ₐᵗ b ≤ C`. If `∫ₐᵗ y ≤ I` and `8 A C² I < 1`, the right side is less than `2 C`. So `y`
cannot reach `2 C`: at the first time at which it did, the bound would give `y < 2 C` there. The
bound for `∫ y` comes from outside (in the application, from the energy inequality) or from the
bootstrap itself, where `y ≤ 2 C` gives `∫ₐᵗ y ≤ 2 C (T - a)`.

The second lemma is Gronwall's inequality for `z' ≤ (γ z + β) z + b`. The factor `γ z + β` is
treated as a coefficient. Its integral is at most `γ J + β (T - a)` when `∫ₐᵗ z ≤ J`. Multiplying
by the exponential of minus the primitive of the coefficient gives a function that does not
increase.

The weighted inequality of arithmetic and geometric means is used in a form without roots: from
`b^(k+1) ≤ X^k ζ` it gives `b ≤ (k X + ζ) / (k + 1)`. This splits a product of two quantities
into a sum.

## Main results

* **general lemma** `NavierStokesR3.Regularity.le_two_mul_of_deriv_le_pow_four`: the bootstrap. For
  reals `A, C ≥ 0` and functions `y`, `b` continuous on `[a, T]`, with `y ≥ 0` there and `y`
  differentiable on `(a, T)`: if `y' ≤ A y⁴ + b` on `(a, T)`, if `y a + ∫ₐᵗ b ≤ C` and
  `∫ₐᵗ y ≤ I` for every `t ∈ [a, T]`, and if `8 A C² I < 1`, then `y ≤ 2 C` on `[a, T]`.
* **general lemma** `NavierStokesR3.Regularity.le_two_mul_of_deriv_le_pow_four_of_pos`: the same for
  `C > 0`, with the bound `∫ₐᵗ y ≤ I` asked only at the times `t` with `y ≤ 2 C` on `[a, t)`.
* **general lemma** `NavierStokesR3.Regularity.le_mul_exp_of_deriv_le`: Gronwall's inequality. For
  `γ, β ≥ 0` and continuous `z, b ≥ 0` on `[a, T]` with `z a = 0` and `z` differentiable on
  `(a, T)`: if `z' ≤ (γ z + β) z + b` on `(a, T)`, and `∫ₐᵗ b ≤ B` and `∫ₐᵗ z ≤ J` for every
  `t ∈ [a, T]`, then `z ≤ B exp (γ J + β (T - a))` on `[a, T]`.
* **general lemma** `NavierStokesR3.Regularity.add_integral_le_of_deriv_add_le`: for `y`, `z`, `g`
  continuous on `[a, T]` and every real `c`, a differential inequality `y' + c z ≤ g` on `(a, T)`
  integrates to `y t + c ∫ₐᵗ z ≤ y a + ∫ₐᵗ g` for `t ∈ [a, T]`.
* **general lemma** `NavierStokesR3.Regularity.le_of_pow_succ_le`: the weighted inequality of
  arithmetic and geometric means with weights `(k/(k+1), 1/(k+1))` in polynomial form, for every
  natural `k` and reals `X, ζ ≥ 0`. `abs_le_of_pow_eight_le` and `le_of_pow_four_le` are the cases
  `k = 7` and `k = 3`.

## Relations

* The module uses Mathlib only: `Real.geom_mean_le_arith_mean2_weighted` for
  `le_of_pow_succ_le`, `antitoneOn_of_deriv_nonpos` for the two comparison functions, and
  `intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le` for
  `add_integral_le_of_deriv_add_le`.
* Inside the module: `abs_le_of_pow_eight_le` and `le_of_pow_four_le` are corollaries of
  `le_of_pow_succ_le`. `le_two_mul_of_deriv_le_pow_four` is a corollary of
  `le_two_mul_of_deriv_le_pow_four_of_pos`, applied with `C + ε` in place of `C`.
* `NavierStokes.Regularity.Enstrophy` uses `abs_le_of_pow_eight_le` (in
  `exists_deriv_dissipation_le`) and `le_of_pow_four_le` (in `exists_deriv_palinstrophy_le`).
* `NavierStokes.Regularity.ForceBound` uses `add_integral_le_of_deriv_add_le` (in
  `RestFlow.energy_dissipation_le` and `exists_norm_le_of_dissipation_le`),
  `le_two_mul_of_deriv_le_pow_four` (in `RestFlow.dissipation_le_of_small` and
  `candidate_dissipation_rate`), `le_two_mul_of_deriv_le_pow_four_of_pos` (in
  `candidate_dissipation_rate`) and `le_mul_exp_of_deriv_le` (in
  `exists_norm_le_of_dissipation_le`).

## What stays open

* The bootstrap is stated for the fourth power only, the power of the inequality of
  `NavierStokes.Regularity.Enstrophy`. Other powers are not stated.
* The constants `2` and `8` of the bootstrap are those of the proof. No statement says that they
  are optimal.
* Gronwall's inequality is stated for `z a = 0` only.
* The differential inequalities are on a compact interval `[a, T]`. The applications use them on
  `[0, t]` or `[t₀, t]` for each `t < 1`.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace NavierStokesR3.Regularity

/-- **The weighted inequality of arithmetic and geometric means in polynomial form**, with the
weights `k/(k+1)` and `1/(k+1)`: if `X, ζ ≥ 0` and `b^(k+1) ≤ X^k ζ` then
`b ≤ (k X + ζ) / (k + 1)`. Here `k` is any natural number and `b` any real.

Why it matters: it splits a product in the two differential inequalities of
`NavierStokes.Regularity.Enstrophy` without fractional powers (the cases `k = 7` and `k = 3`).
Proof idea: `X^k ζ` is the power `k + 1` of `X^(k/(k+1)) ζ^(1/(k+1))`, which is at most the
weighted mean `(k X + ζ) / (k + 1)` (`Real.geom_mean_le_arith_mean2_weighted`); then compare the
powers `k + 1` of the two sides. -/
theorem le_of_pow_succ_le {b X ζ : ℝ} (k : ℕ) (hX : 0 ≤ X) (hζ : 0 ≤ ζ)
    (h : b ^ (k + 1) ≤ X ^ k * ζ) : b ≤ (k * X + ζ) / (k + 1) := by
  have hk : (0 : ℝ) < k + 1 := by positivity
  have hm : 0 ≤ (k * X + ζ) / (k + 1) := by positivity
  have hw := Real.geom_mean_le_arith_mean2_weighted (w₁ := k / (k + 1)) (w₂ := 1 / (k + 1))
    (by positivity) (by positivity) hX hζ (by field_simp)
  have hg : 0 ≤ X ^ (k / (k + 1) : ℝ) * ζ ^ (1 / (k + 1) : ℝ) :=
    mul_nonneg (Real.rpow_nonneg hX _) (Real.rpow_nonneg hζ _)
  have hpow : (X ^ (k / (k + 1) : ℝ) * ζ ^ (1 / (k + 1) : ℝ)) ^ (k + 1) = X ^ k * ζ := by
    rw [mul_pow, ← Real.rpow_natCast (X ^ (k / (k + 1) : ℝ)) (k + 1), ← Real.rpow_mul hX,
      ← Real.rpow_natCast (ζ ^ (1 / (k + 1) : ℝ)) (k + 1), ← Real.rpow_mul hζ]
    have h1 : (k / (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) = k := by
      push_cast
      field_simp
    have h2 : (1 / (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) = 1 := by
      push_cast
      field_simp
    rw [h1, h2, Real.rpow_natCast, Real.rpow_one]
  have hle : b ^ (k + 1) ≤ ((k * X + ζ) / (k + 1)) ^ (k + 1) := by
    calc b ^ (k + 1) ≤ X ^ k * ζ := h
      _ = (X ^ (k / (k + 1) : ℝ) * ζ ^ (1 / (k + 1) : ℝ)) ^ (k + 1) := hpow.symm
      _ ≤ ((k * X + ζ) / (k + 1)) ^ (k + 1) := by
        apply pow_le_pow_left₀ hg
        calc X ^ (k / (k + 1) : ℝ) * ζ ^ (1 / (k + 1) : ℝ)
            ≤ k / (k + 1) * X + 1 / (k + 1) * ζ := hw
          _ = (k * X + ζ) / (k + 1) := by ring
  exact le_of_pow_le_pow_left₀ (Nat.succ_ne_zero k) hm hle

/-- The weights `7/8` and `1/8`: if `P⁸ ≤ X⁷ ζ` with `X, ζ ≥ 0` then `|P| ≤ (7 X + ζ) / 8`.

Why it matters: it bounds the pairing of the Laplacian with the advection term in
`exists_deriv_dissipation_le`.
Proof idea: `le_of_pow_succ_le` with `k = 7` for `|P|`, because `|P|⁸ = P⁸`. -/
theorem abs_le_of_pow_eight_le {P X ζ : ℝ} (hX : 0 ≤ X) (hζ : 0 ≤ ζ) (h : P ^ 8 ≤ X ^ 7 * ζ) :
    |P| ≤ (7 * X + ζ) / 8 := by
  have h8 : |P| ^ (7 + 1) ≤ X ^ 7 * ζ := by
    have he : |P| ^ (7 + 1) = P ^ 8 := by
      rw [show (7 : ℕ) + 1 = 8 from rfl, ← abs_pow, abs_of_nonneg (by positivity)]
    rw [he]
    exact h
  have := le_of_pow_succ_le 7 hX hζ h8
  norm_num at this
  exact this

/-- The weights `3/4` and `1/4`: if `b⁴ ≤ X³ ζ` with `X, ζ ≥ 0` then `b ≤ (3 X + ζ) / 4`.

Why it matters: it lets the viscous term absorb the third derivatives of the velocity in
`exists_deriv_palinstrophy_le`.
Proof idea: `le_of_pow_succ_le` with `k = 3`. -/
theorem le_of_pow_four_le {b X ζ : ℝ} (hX : 0 ≤ X) (hζ : 0 ≤ ζ)
    (h : b ^ 4 ≤ X ^ 3 * ζ) : b ≤ (3 * X + ζ) / 4 := by
  have := le_of_pow_succ_le 3 hX hζ h
  norm_num at this
  exact this

/-- The primitive of a function that is continuous on `[a, T]` is continuous on `[a, T]`. -/
private theorem continuousOn_primitive {f : ℝ → ℝ} {a T : ℝ} (hf : ContinuousOn f (Icc a T)) :
    ContinuousOn (fun r ↦ ∫ s in a..r, f s) (Icc a T) := by
  rcases lt_or_ge T a with hT | hT
  · rw [Icc_eq_empty (not_le.mpr hT)]
    exact continuousOn_empty _
  · have hint : IntegrableOn f (uIcc a T) := by
      rw [uIcc_of_le hT]
      exact hf.integrableOn_Icc
    simpa only [uIcc_of_le hT] using intervalIntegral.continuousOn_primitive_interval hint

/-- The primitive of a function that is continuous on `[a, T]` has that function as its
derivative at interior points. -/
private theorem hasDerivAt_primitive {f : ℝ → ℝ} {a T t : ℝ} (hf : ContinuousOn f (Icc a T))
    (ht : t ∈ Ioo a T) : HasDerivAt (fun r ↦ ∫ s in a..r, f s) (f t) t := by
  have hsub : Icc a t ⊆ Icc a T := Icc_subset_Icc_right ht.2.le
  exact intervalIntegral.integral_hasDerivAt_right
    ((hf.mono hsub).intervalIntegrable_of_Icc ht.1.le)
    ((hf.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht)
    (hf.continuousAt (Icc_mem_nhds ht.1 ht.2))

/-- **Integrating a differential inequality with a dissipation term.** If `y' + c z ≤ g` on
`(a, T)` with `y`, `z`, `g` continuous on `[a, T]`, then
`y t + c ∫ₐᵗ z ≤ y a + ∫ₐᵗ g` for `t ∈ [a, T]`. The real `c` has any sign.

Why it matters: it gives the energy bound from rest (`RestFlow.energy_dissipation_le`) and the
bound for the time integral of `∫ ‖Δu‖²` in `exists_norm_le_of_dissipation_le`.
Proof idea: `y' ≤ g - c z` on `(a, t)`, and a function whose derivative is at most a continuous
function grows by at most the integral of that function. -/
theorem add_integral_le_of_deriv_add_le {y y' z g : ℝ → ℝ} {a T c : ℝ}
    (hy : ContinuousOn y (Icc a T)) (hz : ContinuousOn z (Icc a T))
    (hg : ContinuousOn g (Icc a T))
    (hd : ∀ t ∈ Ioo a T, HasDerivAt y (y' t) t)
    (hle : ∀ t ∈ Ioo a T, y' t + c * z t ≤ g t) :
    ∀ t ∈ Icc a T, y t + c * ∫ s in a..t, z s ≤ y a + ∫ s in a..t, g s := by
  intro t ht
  have hsub : Icc a t ⊆ Icc a T := Icc_subset_Icc_right ht.2
  have hgi : IntervalIntegrable g volume a t := (hg.mono hsub).intervalIntegrable_of_Icc ht.1
  have hzi : IntervalIntegrable (fun s ↦ c * z s) volume a t :=
    ((continuousOn_const.mul hz).mono hsub).intervalIntegrable_of_Icc ht.1
  have h : y t - y a ≤ ∫ s in a..t, (g s - c * z s) :=
    intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le ht.1 (hy.mono hsub)
      (fun s hs ↦ (hd s ⟨hs.1, hs.2.trans_le ht.2⟩).hasDerivWithinAt)
      ((hg.sub (continuousOn_const.mul hz)).mono hsub).integrableOn_Icc
      (fun s hs ↦ by linarith [hle s ⟨hs.1, hs.2.trans_le ht.2⟩])
  rw [intervalIntegral.integral_sub hgi hzi, intervalIntegral.integral_const_mul] at h
  linarith

/-- **The bootstrap for `C > 0`, with a conditional bound for the integral.** Let `A ≥ 0`,
`C > 0`, and let `y` and `b` be continuous on `[a, T]`, with `y ≥ 0` there and `y` differentiable
on `(a, T)` with `y' ≤ A y⁴ + b`. Assume `y a + ∫ₐᵗ b ≤ C` for every `t ∈ [a, T]`, and
`∫ₐᵗ y ≤ I` for every `t ∈ [a, T]` such that `y ≤ 2 C` on `[a, t)`. If `8 A C² I < 1` then
`y ≤ 2 C` on `[a, T]`. The integral bound may come from outside (an energy estimate), or from the
bootstrap itself with `I = 2 C (T - a)`.

Why it matters: with `I = 2 C (T - a)` the bootstrap needs no outer bound for the integral;
`candidate_dissipation_rate` uses this form, started at a time `t₀ < 1`.
Proof idea: let `τ` be the first time with `y τ ≥ 2 C`. On `[a, τ]` the function
`y - A (2 C)³ ∫ₐ y - ∫ₐ b` does not increase, because `y⁴ ≤ (2 C)³ y` there. So
`y τ ≤ C + A (2 C)³ I < 2 C`, a contradiction. -/
theorem le_two_mul_of_deriv_le_pow_four_of_pos {y y' b : ℝ → ℝ} {a T A C I : ℝ}
    (hA : 0 ≤ A) (hC : 0 < C)
    (hy : ContinuousOn y (Icc a T)) (hpos : ∀ t ∈ Icc a T, 0 ≤ y t)
    (hd : ∀ t ∈ Ioo a T, HasDerivAt y (y' t) t)
    (hle : ∀ t ∈ Ioo a T, y' t ≤ A * y t ^ 4 + b t)
    (hb : ContinuousOn b (Icc a T)) (hbC : ∀ t ∈ Icc a T, y a + ∫ s in a..t, b s ≤ C)
    (hI : ∀ t ∈ Icc a T, (∀ s ∈ Ico a t, y s ≤ 2 * C) → ∫ s in a..t, y s ≤ I)
    (hsmall : 8 * A * C ^ 2 * I < 1) :
    ∀ t ∈ Icc a T, y t ≤ 2 * C := by
  intro t₁ ht₁
  by_contra hlt'
  have hlt : 2 * C < y t₁ := not_le.mp hlt'
  -- the first time at which `y` reaches `2 C`
  have hyt₁ : ContinuousOn y (Icc a t₁) := hy.mono (Icc_subset_Icc_right ht₁.2)
  have hSclosed : IsClosed (Icc a t₁ ∩ y ⁻¹' Ici (2 * C)) :=
    hyt₁.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hSne : (Icc a t₁ ∩ y ⁻¹' Ici (2 * C)).Nonempty := ⟨t₁, ⟨ht₁.1, le_rfl⟩, hlt.le⟩
  have hSbdd : BddBelow (Icc a t₁ ∩ y ⁻¹' Ici (2 * C)) := ⟨a, fun t ht ↦ ht.1.1⟩
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = sInf (Icc a t₁ ∩ y ⁻¹' Ici (2 * C)) := ⟨_, rfl⟩
  have hmem : τ ∈ Icc a t₁ ∩ y ⁻¹' Ici (2 * C) := hτ ▸ hSclosed.csInf_mem hSne hSbdd
  have hτ₁ : τ ∈ Icc a t₁ := hmem.1
  have hτT : τ ∈ Icc a T := ⟨hτ₁.1, hτ₁.2.trans ht₁.2⟩
  have hyτ : 2 * C ≤ y τ := hmem.2
  have hbelow (t : ℝ) (ht : t ∈ Ico a τ) : y t < 2 * C := by
    by_contra hge
    have hle' : τ ≤ t := hτ ▸ csInf_le hSbdd ⟨⟨ht.1, ht.2.le.trans hτ₁.2⟩, not_lt.mp hge⟩
    exact (not_le_of_gt ht.2) hle'
  -- the comparison function is antitone on `[a, τ]`
  have hsub : Icc a τ ⊆ Icc a T := Icc_subset_Icc_right hτT.2
  have hyτc : ContinuousOn y (Icc a τ) := hy.mono hsub
  have hbτc : ContinuousOn b (Icc a τ) := hb.mono hsub
  obtain ⟨G, hG⟩ : ∃ G : ℝ → ℝ, ∀ r, G r = y r - A * (2 * C) ^ 3 * (∫ s in a..r, y s) -
      ∫ s in a..r, b s := ⟨_, fun _ ↦ rfl⟩
  have hGfun : G = fun r ↦ y r - A * (2 * C) ^ 3 * (∫ s in a..r, y s) -
      ∫ s in a..r, b s := funext hG
  have hGc : ContinuousOn G (Icc a τ) := by
    rw [hGfun]
    exact (hyτc.sub (continuousOn_const.mul (continuousOn_primitive hyτc))).sub
      (continuousOn_primitive hbτc)
  have hGd (r : ℝ) (hr : r ∈ Ioo a τ) :
      HasDerivAt G (y' r - A * (2 * C) ^ 3 * y r - b r) r := by
    rw [hGfun]
    exact ((hd r ⟨hr.1, hr.2.trans_le hτT.2⟩).sub
      ((hasDerivAt_primitive hyτc hr).const_mul (A * (2 * C) ^ 3))).sub
      (hasDerivAt_primitive hbτc hr)
  have hanti : AntitoneOn G (Icc a τ) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc a τ) hGc ?_ ?_
    · rw [interior_Icc]
      exact fun r hr ↦ (hGd r hr).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro r hr
      rw [(hGd r hr).deriv]
      have hr' : r ∈ Ioo a T := ⟨hr.1, hr.2.trans_le hτT.2⟩
      have hy0 : 0 ≤ y r := hpos r (Ioo_subset_Icc_self hr')
      have hy2 : y r ≤ 2 * C := (hbelow r ⟨hr.1.le, hr.2⟩).le
      have hcube : y r ^ 3 ≤ (2 * C) ^ 3 := pow_le_pow_left₀ hy0 hy2 3
      have hprod : A * y r ^ 4 ≤ A * (2 * C) ^ 3 * y r := by
        have h := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hcube hy0) hA
        calc A * y r ^ 4 = A * (y r ^ 3 * y r) := by ring
          _ ≤ A * ((2 * C) ^ 3 * y r) := h
          _ = A * (2 * C) ^ 3 * y r := by ring
      have hler := hle r hr'
      linarith
  -- at the time `τ`: `2 C ≤ y τ ≤ C + A (2 C)³ I < 2 C`
  have hG0 : G a = y a := by rw [hG]; simp
  have hGτ : G τ ≤ G a := hanti ⟨le_rfl, hτT.1⟩ ⟨hτT.1, le_rfl⟩ hτT.1
  rw [hG0, hG τ] at hGτ
  have hIτ := hI τ hτT fun s hs ↦ (hbelow s hs).le
  have hbτ := hbC τ hτT
  have hA8 : 0 ≤ A * (2 * C) ^ 3 := by positivity
  have hAI : A * (2 * C) ^ 3 * (∫ s in a..τ, y s) ≤ A * (2 * C) ^ 3 * I :=
    mul_le_mul_of_nonneg_left hIτ hA8
  have hlast : A * (2 * C) ^ 3 * I < C := by
    have h := mul_lt_mul_of_pos_left hsmall hC
    calc A * (2 * C) ^ 3 * I = C * (8 * A * C ^ 2 * I) := by ring
      _ < C * 1 := h
      _ = C := mul_one C
  linarith

/-- **The bootstrap.** Let `A, C ≥ 0`, and let `y` and `b` be continuous on `[a, T]`, with
`y ≥ 0` there and `y` differentiable on `(a, T)` with `y' ≤ A y⁴ + b`. Assume
`y a + ∫ₐᵗ b ≤ C` and `∫ₐᵗ y ≤ I` for every `t ∈ [a, T]`. If `8 A C² I < 1` then `y ≤ 2 C` on
`[a, T]`. A statement about real functions; no equation is used.

Why it matters: applied to the Dirichlet energy of a flow from rest, with the energy bound for
`∫ y`, it gives `RestFlow.dissipation_le_of_small`, whose contrapositive is the necessary bound
`candidate_force_product_ge` for the force of every flow of Theorem 1.1.
Proof idea: the case `C > 0` (`le_two_mul_of_deriv_le_pow_four_of_pos`) with `C + ε` in place of
`C`, for `ε > 0` so small that `8 A (C + ε)² I < 1` still holds; then let `ε` tend to zero. -/
@[answers force : lemma]
theorem le_two_mul_of_deriv_le_pow_four {y y' b : ℝ → ℝ} {a T A C I : ℝ}
    (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hy : ContinuousOn y (Icc a T)) (hpos : ∀ t ∈ Icc a T, 0 ≤ y t)
    (hd : ∀ t ∈ Ioo a T, HasDerivAt y (y' t) t)
    (hle : ∀ t ∈ Ioo a T, y' t ≤ A * y t ^ 4 + b t)
    (hb : ContinuousOn b (Icc a T)) (hbC : ∀ t ∈ Icc a T, y a + ∫ s in a..t, b s ≤ C)
    (hI : ∀ t ∈ Icc a T, ∫ s in a..t, y s ≤ I) (hsmall : 8 * A * C ^ 2 * I < 1) :
    ∀ t ∈ Icc a T, y t ≤ 2 * C := by
  intro t ht
  have hT : a ≤ T := ht.1.trans ht.2
  have hI0 : 0 ≤ I := by
    have h := hI a ⟨le_rfl, hT⟩
    simpa using h
  apply le_of_forall_pos_le_add
  intro δ hδ
  -- enlarge `C` by a small `ε > 0` that keeps the smallness condition
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = 1 - 8 * A * C ^ 2 * I := ⟨_, rfl⟩
  have hspos : 0 < s := by rw [hs]; linarith
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = 8 * A * I * (2 * C + 1) := ⟨_, rfl⟩
  have hm0 : 0 ≤ m := by rw [hm]; positivity
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = min (δ / 2) (min 1 (s / (m + 1))) := ⟨_, rfl⟩
  have hεpos : 0 < ε := by
    rw [hε]
    exact lt_min (by positivity) (lt_min one_pos (by positivity))
  have hε1 : ε ≤ 1 := by rw [hε]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hεs : ε ≤ s / (m + 1) := by rw [hε]; exact (min_le_right _ _).trans (min_le_right _ _)
  have hεδ : ε ≤ δ / 2 := by rw [hε]; exact min_le_left _ _
  have hmε : m * ε < s := by
    have h1 : ε * (m + 1) ≤ s := (le_div_iff₀ (by positivity)).mp hεs
    nlinarith
  have hsmall' : 8 * A * (C + ε) ^ 2 * I < 1 := by
    have hsq : ε ^ 2 ≤ ε := by nlinarith
    have hAI : 0 ≤ 8 * A * I := by positivity
    have hexp : 8 * A * (C + ε) ^ 2 * I =
        8 * A * C ^ 2 * I + 8 * A * I * (2 * C * ε + ε ^ 2) := by ring
    have hbound : 8 * A * I * (2 * C * ε + ε ^ 2) ≤ m * ε := by
      rw [hm]
      have h2 : 2 * C * ε + ε ^ 2 ≤ (2 * C + 1) * ε := by nlinarith
      calc 8 * A * I * (2 * C * ε + ε ^ 2) ≤ 8 * A * I * ((2 * C + 1) * ε) :=
            mul_le_mul_of_nonneg_left h2 hAI
        _ = 8 * A * I * (2 * C + 1) * ε := by ring
    rw [hexp]
    linarith
  -- the case `C > 0` with `C + ε` gives `y t ≤ 2 (C + ε) ≤ 2 C + δ`
  have h := le_two_mul_of_deriv_le_pow_four_of_pos hA (add_pos_of_nonneg_of_pos hC hεpos) hy
    hpos hd hle hb (fun r hr ↦ (hbC r hr).trans (le_add_of_nonneg_right hεpos.le))
    (fun r hr _ ↦ hI r hr) hsmall' t ht
  linarith

/-- **Gronwall's inequality with a coefficient that is linear in the unknown.** Let
`γ, β ≥ 0`, and let `z` and `b` be continuous and nonnegative on `[a, T]`, with `z a = 0` and `z`
differentiable on `(a, T)` with `z' ≤ (γ z + β) z + b`. Assume `∫ₐᵗ b ≤ B` and `∫ₐᵗ z ≤ J` for
every `t ∈ [a, T]`. Then `z ≤ B exp (γ J + β (T - a))` on `[a, T]`.

Why it matters: it bounds `∫ ‖Δu‖²` of a smooth flow from rest whose Dirichlet energy is bounded
(`exists_norm_le_of_dissipation_le`); there the time integral of `∫ ‖Δu‖²` is bounded by the
first inequality.
Proof idea: with `Φ = exp (-∫ₐ (γ z + β))`, the function `z Φ - ∫ₐ b Φ` does not increase and
vanishes at `a`. So `z Φ ≤ ∫ₐ b ≤ B`, and `1 / Φ ≤ exp (γ J + β (T - a))`. -/
theorem le_mul_exp_of_deriv_le {z z' b : ℝ → ℝ} {a T γ β B J : ℝ}
    (hγ : 0 ≤ γ) (hβ : 0 ≤ β)
    (hz : ContinuousOn z (Icc a T)) (hz0 : z a = 0) (hpos : ∀ t ∈ Icc a T, 0 ≤ z t)
    (hd : ∀ t ∈ Ioo a T, HasDerivAt z (z' t) t)
    (hle : ∀ t ∈ Ioo a T, z' t ≤ (γ * z t + β) * z t + b t)
    (hb : ContinuousOn b (Icc a T)) (hb0 : ∀ t ∈ Icc a T, 0 ≤ b t)
    (hbB : ∀ t ∈ Icc a T, ∫ s in a..t, b s ≤ B)
    (hJ : ∀ t ∈ Icc a T, ∫ s in a..t, z s ≤ J) :
    ∀ t ∈ Icc a T, z t ≤ B * Real.exp (γ * J + β * (T - a)) := by
  intro t ht
  have hT : a ≤ T := ht.1.trans ht.2
  -- the coefficient, its primitive and the integrating factor
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ → ℝ, ∀ r, c r = γ * z r + β := ⟨_, fun _ ↦ rfl⟩
  have hcfun : c = fun r ↦ γ * z r + β := funext hcdef
  have hc : ContinuousOn c (Icc a T) := by
    rw [hcfun]
    exact (continuousOn_const.mul hz).add continuousOn_const
  obtain ⟨F, hFdef⟩ : ∃ F : ℝ → ℝ, ∀ r, F r = ∫ s in a..r, c s := ⟨_, fun _ ↦ rfl⟩
  have hFfun : F = fun r ↦ ∫ s in a..r, c s := funext hFdef
  have hFc : ContinuousOn F (Icc a T) := by rw [hFfun]; exact continuousOn_primitive hc
  have hFd (r : ℝ) (hr : r ∈ Ioo a T) : HasDerivAt F (c r) r := by
    rw [hFfun]; exact hasDerivAt_primitive hc hr
  have hF0 (r : ℝ) (hr : r ∈ Icc a T) : 0 ≤ F r := by
    rw [hFdef]
    exact intervalIntegral.integral_nonneg hr.1 fun s hs ↦ by
      rw [hcdef]
      exact add_nonneg (mul_nonneg hγ (hpos s ⟨hs.1, hs.2.trans hr.2⟩)) hβ
  obtain ⟨Φ, hΦdef⟩ : ∃ Φ : ℝ → ℝ, ∀ r, Φ r = Real.exp (-F r) := ⟨_, fun _ ↦ rfl⟩
  have hΦfun : Φ = fun r ↦ Real.exp (-F r) := funext hΦdef
  have hΦc : ContinuousOn Φ (Icc a T) := by
    rw [hΦfun]; exact Real.continuous_exp.comp_continuousOn hFc.neg
  have hΦd (r : ℝ) (hr : r ∈ Ioo a T) : HasDerivAt Φ (Φ r * -c r) r := by
    rw [hΦfun]; exact (hFd r hr).neg.exp
  have hΦ1 (r : ℝ) (hr : r ∈ Icc a T) : Φ r ≤ 1 := by
    rw [hΦdef]; exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hF0 r hr))
  have hΦpos (r : ℝ) : 0 < Φ r := by rw [hΦdef]; exact Real.exp_pos _
  have hbΦ : ContinuousOn (fun r ↦ b r * Φ r) (Icc a T) := hb.mul hΦc
  -- the function `z Φ - ∫ₐ b Φ` does not increase on `[a, T]`
  obtain ⟨G, hGdef⟩ : ∃ G : ℝ → ℝ, ∀ r, G r = z r * Φ r - ∫ s in a..r, b s * Φ s :=
    ⟨_, fun _ ↦ rfl⟩
  have hGfun : G = fun r ↦ z r * Φ r - ∫ s in a..r, b s * Φ s := funext hGdef
  have hGc : ContinuousOn G (Icc a T) := by
    rw [hGfun]; exact (hz.mul hΦc).sub (continuousOn_primitive hbΦ)
  have hGd (r : ℝ) (hr : r ∈ Ioo a T) :
      HasDerivAt G (z' r * Φ r + z r * (Φ r * -c r) - b r * Φ r) r := by
    rw [hGfun]; exact ((hd r hr).mul (hΦd r hr)).sub (hasDerivAt_primitive hbΦ hr)
  have hanti : AntitoneOn G (Icc a T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc a T) hGc ?_ ?_
    · rw [interior_Icc]
      exact fun r hr ↦ (hGd r hr).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro r hr
      rw [(hGd r hr).deriv, hcdef]
      have h := mul_le_mul_of_nonneg_right (hle r hr) (hΦpos r).le
      nlinarith [h]
  have hG0 : G a = 0 := by rw [hGdef]; simp [hz0]
  have hGt := hanti ⟨le_rfl, hT⟩ ht ht.1
  rw [hG0, hGdef t] at hGt
  -- `z t Φ t ≤ ∫ₐᵗ b Φ ≤ ∫ₐᵗ b ≤ B`
  have hsub : Icc a t ⊆ Icc a T := Icc_subset_Icc_right ht.2
  have hint : ∫ s in a..t, b s * Φ s ≤ ∫ s in a..t, b s := by
    apply intervalIntegral.integral_mono_on ht.1
      ((hbΦ.mono hsub).intervalIntegrable_of_Icc ht.1)
      ((hb.mono hsub).intervalIntegrable_of_Icc ht.1)
    intro s hs
    have hs' : s ∈ Icc a T := hsub hs
    calc b s * Φ s ≤ b s * 1 := mul_le_mul_of_nonneg_left (hΦ1 s hs') (hb0 s hs')
      _ = b s := mul_one _
  have hzΦ : z t * Φ t ≤ B := by linarith [hbB t ht]
  have hB : 0 ≤ B := by
    have h := hbB a ⟨le_rfl, hT⟩
    simpa using h
  -- the primitive of the coefficient is at most `γ J + β (T - a)`
  have hFt : F t ≤ γ * J + β * (T - a) := by
    have hzi : IntervalIntegrable z volume a t := (hz.mono hsub).intervalIntegrable_of_Icc ht.1
    have hsplit : F t = γ * (∫ s in a..t, z s) + β * (t - a) := by
      rw [hFdef, hcfun,
        intervalIntegral.integral_add (hzi.const_mul γ) intervalIntegrable_const,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
      simp [mul_comm]
    rw [hsplit]
    exact add_le_add (mul_le_mul_of_nonneg_left (hJ t ht) hγ)
      (mul_le_mul_of_nonneg_left (by linarith [ht.2]) hβ)
  have hexp : z t = z t * Φ t * Real.exp (F t) := by
    rw [hΦdef, mul_assoc, ← Real.exp_add]
    simp
  rw [hexp]
  calc z t * Φ t * Real.exp (F t) ≤ B * Real.exp (F t) :=
        mul_le_mul_of_nonneg_right hzΦ (Real.exp_pos _).le
    _ ≤ B * Real.exp (γ * J + β * (T - a)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hFt) hB

end NavierStokesR3.Regularity
