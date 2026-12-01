/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Uniqueness.FundSolPointwiseAux2
public import NavierStokes.Unforced.Uniqueness.PressureMollifyAux

/-!
# Derivative bounds for convolutions, for the mollifier, and a bound of the potential

## Motivation

The bounds of the mollified test field and of the potential of its divergence rest on three
general facts about convolutions and the Newtonian potential (question `unforced`). This
module proves them, for the uniqueness step of the chain `space`.

## The idea

A derivative of order `k` of a convolution can be put on the smooth compactly supported
factor, so its norm is at most the bound of that derivative times the integral of the norm
of the other factor. The mollifier at the scale `ρ` is a rescaled fixed bump, so its
derivative of order `k` is at most `C ρ^(-(k+3))`. The potential of a function bounded by `A`
and supported in the ball of radius `r` is bounded by `A` times the integral of
`1/(4π |w|)` over a ball of radius of order `r`, which is a constant times `A r²`.

## Main results

* **general lemma** `Breakdown.Internal.norm_iteratedFDeriv_convolution_field_le`: for a continuous
  compactly supported field `ϕ`, a bounded bilinear map `L` and a smooth compactly supported
  `f` whose derivative of order `k` is bounded by `M`, the derivative of order `k` of the
  convolution of `f` and `ϕ` is at most `‖L‖ M ∫ |ϕ|`.
* **general lemma** `Breakdown.Internal.norm_iteratedFDeriv_mollifier_aux`: for each `k` there is
  `C ≥ 0` with `‖Dᵏ mollifier ρ‖ ≤ C ρ^(-(k+3))` for all `ρ > 0`.
* **general lemma** `Breakdown.Internal.abs_potential_le_of_support`: there is `K ≥ 0` such that
  `|potential g (z)| ≤ A K r²` for all `z`, whenever `|g| ≤ A` and `g` vanishes for `|t| > r`.

Four private lemmas treat the bump.

* **general lemma** `Breakdown.FundSol.mollifyPairing_third_bound`, in the last section of the file:
  basic facts that several modules use. Each has its own docstring.

## Relations

The module uses `Breakdown.FundSol.Internal.abs_potential_le` and the integrals of
`NavierStokes.Unforced.Uniqueness.FundSolPointwiseAux2` and
`NavierStokes.Unforced.Uniqueness.FundSolPointwiseAux`, and
`NavierStokes.Unforced.Uniqueness.PressureMollifyAux`.
`NavierStokes.Unforced.Uniqueness.PressureAverageAuxStress` and
`NavierStokes.Unforced.Frac.SpaceMollify` use the results.

The module uses the shared lemmas `Breakdown.FundSol.contDiff_mollifier_aux` and
`Breakdown.FundSol.hasCompactSupport_mollifier` of `NavierStokes.Unforced.Uniqueness.FundSolDefs`.

## What stays open

Nothing: the lemmas are proved in full generality as stated.
-/

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory Set Real Metric Filter Topology

noncomputable section

namespace Breakdown.Internal

/-- For a bounded bilinear map `L`, `‖iteratedFDeriv ℝ k (convolution f ϕ L volume) x‖ ≤ ‖L‖ * M * ∫
y, ‖ϕ y‖` for every `x`. Here `ϕ` is a continuous field with compact support and `f` is smooth with
compact support, with `‖iteratedFDeriv ℝ k f y‖ ≤ M` for all `y`. -/
theorem norm_iteratedFDeriv_convolution_field_le {ϕ : Space → Space} (hϕ : Continuous ϕ)
    (hϕc : HasCompactSupport ϕ) (k : ℕ) :
    ∀ {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G]
      [NormedSpace ℝ G] (L : E →L[ℝ] Space →L[ℝ] G) (f : Space → E), ContDiff ℝ ∞ f →
      HasCompactSupport f → ∀ M : ℝ, (∀ y, ‖iteratedFDeriv ℝ k f y‖ ≤ M) → ∀ x,
      ‖iteratedFDeriv ℝ k (convolution f ϕ L volume) x‖ ≤ ‖L‖ * M * ∫ y, ‖ϕ y‖ := by
  induction k with
  | zero =>
    intro E G _ _ _ _ L f hf hfc M hM x
    rw [norm_iteratedFDeriv_zero, convolution_def]
    have hM' : ∀ y, ‖f y‖ ≤ M := fun y => by simpa using hM y
    have hint : Integrable (fun t => ‖L‖ * M * ‖ϕ (x - t)‖) :=
      ((hϕ.integrable_of_hasCompactSupport hϕc).norm.comp_sub_left x).const_mul _
    calc ‖∫ t, L (f t) (ϕ (x - t))‖ ≤ ∫ t, ‖L‖ * M * ‖ϕ (x - t)‖ :=
          norm_integral_le_of_norm_le hint (Eventually.of_forall fun t => by
            refine (L.le_opNorm₂ _ _).trans ?_
            have := hM' t
            gcongr)
      _ = ‖L‖ * M * ∫ y, ‖ϕ y‖ := by
          rw [integral_const_mul, integral_sub_left_eq_self (fun y => ‖ϕ y‖)]
  | succ k ih =>
    intro E G _ _ _ _ L f hf hfc M hM x
    have hd : fderiv ℝ (convolution f ϕ L volume) =
        convolution (fderiv ℝ f) ϕ (L.precompL Space) volume := by
      funext y
      exact (hfc.hasFDerivAt_convolution_left L (hf.of_le (by exact_mod_cast le_top))
        hϕ.locallyIntegrable y).fderiv
    rw [← norm_iteratedFDeriv_fderiv, hd]
    have h1 := ih (L.precompL Space) (fderiv ℝ f) (hf.fderiv_right (m := ∞) le_rfl)
      (hfc.fderiv (𝕜 := ℝ)) M (fun y => by rw [norm_iteratedFDeriv_fderiv]; exact hM y) x
    refine h1.trans ?_
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
    have hI0 : 0 ≤ ∫ y, ‖ϕ y‖ := integral_nonneg fun y => norm_nonneg _
    have hL := ContinuousLinearMap.norm_precompL_le (Eₗ := Space) L
    gcongr

private theorem mollifier_eq_aux (ρ : ℝ) : FundSol.mollifier ρ =
    (ρ ^ 3 * ∫ y, FundSol.bumpProfile y)⁻¹ •
      (FundSol.bumpProfile ∘ (ρ⁻¹ • ContinuousLinearMap.id ℝ Space)) := by
  funext x
  simp [FundSol.mollifier, smul_eq_mul]

/-- For each `k` there is `C ≥ 0` with `‖Dᵏ mollifier ρ‖ ≤ C ρ^(-(k+3))` for all `ρ > 0`. -/
theorem norm_iteratedFDeriv_mollifier_aux (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ ρ, 0 < ρ → ∀ x,
    ‖iteratedFDeriv ℝ k (FundSol.mollifier ρ) x‖ ≤ C * ρ⁻¹ ^ (k + 3) := by
  obtain ⟨B, hB⟩ := (FundSol.contDiff_bumpProfile.continuous_iteratedFDeriv (m := k)
    (by exact_mod_cast le_top)).bounded_above_of_compact_support
    (FundSol.hasCompactSupport_bumpProfile.iteratedFDeriv (𝕜 := ℝ) k)
  set I := ∫ y, FundSol.bumpProfile y
  refine ⟨|I|⁻¹ * max B 0, by positivity, fun ρ hρ x => ?_⟩
  set Lρ : Space →L[ℝ] Space := ρ⁻¹ • ContinuousLinearMap.id ℝ Space
  have hLn : ‖Lρ‖ ≤ ρ⁻¹ := by
    refine (norm_smul_le _ _).trans ?_
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.2 hρ)]
    exact mul_le_of_le_one_right (inv_pos.2 hρ).le ContinuousLinearMap.norm_id_le
  rw [mollifier_eq_aux, iteratedFDeriv_const_smul_apply
    ((FundSol.contDiff_bumpProfile.comp (ContinuousLinearMap.contDiff (ρ⁻¹ • ContinuousLinearMap.id ℝ Space))).contDiffAt.of_le
      (by exact_mod_cast le_top)), norm_smul,
    Lρ.iteratedFDeriv_comp_right FundSol.contDiff_bumpProfile x (by exact_mod_cast le_top)]
  have h1 := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
    (iteratedFDeriv ℝ k FundSol.bumpProfile (Lρ x)) (fun _ => Lρ)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h1
  have h2 : ‖iteratedFDeriv ℝ k FundSol.bumpProfile (Lρ x)‖ * ‖Lρ‖ ^ k ≤ max B 0 * ρ⁻¹ ^ k := by
    gcongr
    · exact le_max_of_le_left (hB _)
  have h3 : ‖(ρ ^ 3 * I)⁻¹‖ = |I|⁻¹ * ρ⁻¹ ^ 3 := by
    rw [Real.norm_eq_abs, abs_inv, abs_mul, abs_of_pos (pow_pos hρ 3), mul_inv, inv_pow]; ring
  rw [h3]
  calc |I|⁻¹ * ρ⁻¹ ^ 3 * ‖(iteratedFDeriv ℝ k FundSol.bumpProfile (Lρ x)).compContinuousLinearMap
        fun _ => Lρ‖ ≤ |I|⁻¹ * ρ⁻¹ ^ 3 * (max B 0 * ρ⁻¹ ^ k) := by
        gcongr; exact h1.trans h2
    _ = |I|⁻¹ * max B 0 * ρ⁻¹ ^ (k + 3) := by ring

/-- There is `K ≥ 0` such that `|potential g (z)| ≤ A K r²` for all `z`, whenever `r > 0`, `|g| ≤ A`
and `g` vanishes for `|t| > r`. -/
theorem abs_potential_le_of_support : ∃ K : ℝ, 0 ≤ K ∧ ∀ (g : Space → ℝ) (A r : ℝ), 0 < r →
    (∀ t, |g t| ≤ A) → (∀ t, r < ‖t‖ → g t = 0) → ∀ z, |FundSol.potential g z| ≤ A * K * r ^ 2 := by
  set V := volume.real (ball (0 : Space) 1)
  have hV : 0 ≤ V := measureReal_nonneg
  refine ⟨(4 * π)⁻¹ * 54 * V, by positivity, fun g A r hr hA hs z => ?_⟩
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA 0)
  rcases le_or_gt ‖z‖ (2 * r) with hz | hz
  · have h := FundSol.Internal.abs_potential_le (g := g) (A := A) (by linarith : (0 : ℝ) < 2 * r) hA
      (fun t ht => hs t (by linarith)) hz
    rw [FundSol.Internal.integral_ballPow_one (by linarith)] at h
    refine h.trans (le_of_eq ?_)
    ring
  · rw [FundSol.Internal.potential_apply, ← Real.norm_eq_abs]
    have hint : Integrable (fun t => A * (4 * π)⁻¹ * r⁻¹ * FundSol.Internal.ballPow 0 (2 * r) t) :=
      (FundSol.Internal.integrable_ballPow (n := 0) (by norm_num) _).const_mul _
    refine (norm_integral_le_of_norm_le hint (Eventually.of_forall fun t => ?_)).trans ?_
    · rw [Real.norm_eq_abs, abs_mul, FundSol.Internal.abs_kernel]
      by_cases ht : r < ‖t‖
      · rw [hs t ht, abs_zero, zero_mul]
        exact mul_nonneg (by positivity) (FundSol.Internal.ballPow_nonneg _ _ _)
      · have ht' : ‖t‖ ≤ r := not_lt.1 ht
        rw [FundSol.Internal.ballPow_of_lt (by linarith), pow_zero, mul_one]
        have hzt : r ≤ ‖z - t‖ := by
          have := norm_sub_norm_le z t
          linarith
        have hinv : ‖z - t‖⁻¹ ≤ r⁻¹ := inv_anti₀ hr hzt
        calc |g t| * ((4 * π)⁻¹ * ‖z - t‖⁻¹) ≤ A * ((4 * π)⁻¹ * r⁻¹) := by
              gcongr
              exact hA t
          _ = A * (4 * π)⁻¹ * r⁻¹ := by ring
    · rw [integral_const_mul, FundSol.Internal.integral_ballPow_zero (by linarith)]
      have e : A * (4 * π)⁻¹ * r⁻¹ * (V * (2 * r) ^ 3) = A * ((4 * π)⁻¹ * 8 * V) * r ^ 2 := by
        field_simp
        ring
      rw [e]
      gcongr
      · linarith

end Breakdown.Internal

/-! ### Lemmas shared by several modules -/

namespace Breakdown.FundSol

open MeasureTheory Set Real Metric Filter Topology in
open scoped ContDiff ENNReal in
/-- For a smooth field `ϕ` on `ℝ³` with compact support there is `C ≥ 0` such that
`‖iteratedFDeriv ℝ 3 (mollify ρ ϕ) y‖ ≤ C * ρ⁻¹ ^ 6` for every `ρ > 0` and every `y`. The
three derivatives fall on the mollifier, whose third derivative is at most a constant times
`ρ⁻¹ ^ 6`. -/
theorem mollifyPairing_third_bound {ϕ : Space → Space}
    (hϕ : ContDiff ℝ ∞ ϕ) (hc : HasCompactSupport ϕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ ρ, 0 < ρ → ∀ y,
      ‖iteratedFDeriv ℝ 3 (mollify ρ ϕ) y‖ ≤ C * ρ⁻¹ ^ 6 := by
  obtain ⟨C, hC0, hC⟩ := Internal.norm_iteratedFDeriv_mollifier_aux 3
  refine ⟨‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] Space →L[ℝ] Space)‖ * C * ∫ y, ‖ϕ y‖,
    mul_nonneg (mul_nonneg (norm_nonneg _) hC0) (integral_nonneg fun _ => norm_nonneg _),
    fun ρ hρ y => ?_⟩
  have h := Internal.norm_iteratedFDeriv_convolution_field_le hϕ.continuous hc 3
    (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] Space →L[ℝ] Space) (mollifier ρ)
    (contDiff_mollifier_aux ρ) (hasCompactSupport_mollifier hρ)
    (C * ρ⁻¹ ^ 6) (fun x => hC ρ hρ x) y
  calc ‖iteratedFDeriv ℝ 3 (mollify ρ ϕ) y‖ ≤ _ := h
    _ = _ := by ring

end Breakdown.FundSol
