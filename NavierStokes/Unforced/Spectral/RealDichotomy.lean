/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Base.Framework
import PDE.Analysis.Spectral.UnstableSplitting

/-!
# The spectral dichotomy for a compact perturbation, on a real Hilbert space

## Motivation

The transfer theorem takes one fact of spectral theory as its hypothesis
(`Breakdown.DichotomyHolds`): a compact perturbation `T₀ + C` of an operator of small norm on a
real Hilbert space splits into a part whose powers decay like `r₁ⁿ` and a finite dimensional
invariant part on which the powers grow at least like `r₂ⁿ`, with `r₁ < r₂` in a given
interval. This module proves that fact (step 2 of the chain, a solution that follows the
orbit; question `unforced`). The chains space, torus, weak, cell and fractional reach it.

## The idea

The fact is general spectral theory, and PDEAtlas has it. The package of the authors proved it
in twelve modules of this folder, with a complexification of its own; in this repository the
proof is taken from PDEAtlas, and this module is what is left of the folder. Between `α` and
`β` there is a circle that carries no spectrum of the complexification of `T = T₀ + C`
(`PDE.Analysis.Spectral.exists_radius_notMem_spectrum_of_pow_bound`), because outside every
disc of radius greater than `b` the spectrum of `T` is finite. For such a
circle PDEAtlas gives a real projection `P` on the spectral part outside the circle
(`PDE.Analysis.Spectral.unstableProjection`) and an inverse `W` of `T` on its range
(`PDE.Analysis.Spectral.unstableInverse`), both commuting with `T`, with `‖Tⁿ (1 - P)‖ ≤ M ρ₁ⁿ`
for some `ρ₁` below the radius, `‖Wⁿ P‖ ≤ M ρ₂⁻ⁿ` for some `ρ₂` above it, and `P` of finite
rank. The powers of `W` invert the powers of `T` on the range of `P`, which turns the second
bound into the growth bound of the statement, and `W` gives a preimage under `T` in the range.

## Main results

* **general lemma** `Breakdown.dichotomyHolds`: the proposition `DichotomyHolds` of
  `NavierStokes.Unforced.Base.Framework`. Let `T₀`, `C` be bounded operators on a real Hilbert
  space with `0 ≤ b ≤ α < β`, `‖T₀‖ ≤ b` and `C` compact. Then there are `α < r₁ < r₂ < β`,
  `K > 0` and an operator `Pu` with: `Pu * Pu = Pu`; `Pu` commutes with `T₀ + C`; the range of
  `Pu` is finite dimensional; `‖(T₀ + C)ⁿ (1 - Pu)‖ ≤ K r₁ⁿ`;
  `‖Pu x‖ ≤ K r₂⁻ⁿ ‖(T₀ + C)ⁿ Pu x‖`; and `T₀ + C` maps the range of `Pu` onto itself.

## Relations

The module uses the theorems of `PDE.Analysis.Spectral.UnstableSplitting` and
`PDE.Analysis.Spectral.CompactPerturbation` of PDEAtlas. It does not use
`PDE.Analysis.Spectral.exists_unstable_splitting`, which asks for an eigenvector with an
eigenvalue greater than one. `Breakdown.dichotomyHolds` is passed to
`Breakdown.transferHolds_of_dichotomy` in `NavierStokes.Unforced.Uniqueness.Space` and
`NavierStokes.Unforced.Weak.OrbitBreakdown`, and is used in `NavierStokes.Unforced.Torus.Main`
and `NavierStokes.Unforced.Frac.ScaledExports`.

## What stays open

Nothing: the dichotomy is proved in full generality as stated. It is a theorem of functional
analysis and does not mention the equations.
-/

@[expose] public section

open PDE.Analysis.Spectral PDE.Analysis.Complexification

namespace Breakdown

/-- The spectral dichotomy for a compact perturbation `T₀ + C` on a real Hilbert space, in the
form of the proposition `DichotomyHolds`: from the unstable projection and the unstable inverse
of PDEAtlas for a circle between `α` and `β` that carries no spectrum. -/
theorem dichotomyHolds : DichotomyHolds := by
  intro X _ _ _ T₀ C b α β hb hbα hαβ hT₀ hC
  set T : X →L[ℝ] X := T₀ + C with hT
  -- two radii between `α` and `β`, and a circle between them that carries no spectrum
  have hαa : α < α + (β - α) / 3 := by linarith
  have hac : α + (β - α) / 3 < α + 2 * (β - α) / 3 := by linarith
  have hcβ : α + 2 * (β - α) / 3 < β := by linarith
  have hpow : ∀ n : ℕ, ‖T₀ ^ n‖ ≤ 1 * b ^ n := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [pow_zero, pow_zero, mul_one, ContinuousLinearMap.one_def]
      exact ContinuousLinearMap.norm_id_le
    · rw [one_mul]
      exact (norm_pow_le' T₀ hn).trans (pow_le_pow_left₀ (norm_nonneg _) hT₀ n)
  have hTc : complexify T = complexify T₀ + complexify C := by rw [hT, complexify_add]
  have hpowc : ∀ n : ℕ, ‖complexify T₀ ^ n‖ ≤ 1 * b ^ n := fun n ↦ by
    rw [← complexify_pow, norm_complexify]
    exact hpow n
  obtain ⟨r, har, hrc, hfree⟩ := exists_radius_notMem_spectrum_of_pow_bound hTc
    (isCompactOperator_complexify hC) hpowc hb (hbα.trans_lt hαa) hac
  have hbr : b < r := (hbα.trans_lt hαa).trans har
  have hr : 0 < r := hb.trans_lt hbr
  set P : X →L[ℝ] X := unstableProjection T r with hP
  set W : X →L[ℝ] X := unstableInverse T r with hW
  have hPP : P * P = P := isIdempotentElem_unstableProjection hfree
  have hTW : T * W = P := mul_unstableInverse hr hfree
  have hWT : W * T = P := unstableInverse_mul hr hfree
  have hPW : P * W = W := unstableProjection_mul_unstableInverse hr hfree
  have hcomm : Commute P T := (commute_unstableProjection (Commute.refl T) r).symm
  have hPTn : ∀ n : ℕ, P * T ^ n = T ^ n * P := fun n ↦ (hcomm.pow_right n).eq
  obtain ⟨ρ₁, M₁, hρ₁, hρ₁r, hM₁, hstable⟩ :=
    exists_norm_pow_mul_one_sub_unstableProjection_le hr hfree
  obtain ⟨ρ₂, M₂, hrρ₂, hM₂, hunstable⟩ := exists_norm_unstableInverse_pow_mul_le hr hfree
  have hK : 0 < max M₁ M₂ + 1 := by linarith [le_max_left M₁ M₂]
  have hr₂ : 0 < min ρ₂ (α + 2 * (β - α) / 3) := hr.trans (lt_min hrρ₂ hrc)
  -- `Wⁿ` inverts `Tⁿ` on the range of `P`
  have hinv : ∀ n : ℕ, W ^ n * T ^ n * P = P := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc W ^ (n + 1) * T ^ (n + 1) * P = W ^ n * (W * T) * (T ^ n * P) := by
            rw [pow_succ, pow_succ']
            simp only [mul_assoc]
        _ = W ^ n * (P * T ^ n) * P := by rw [hWT]; simp only [mul_assoc]
        _ = W ^ n * T ^ n * (P * P) := by rw [hPTn n]; simp only [mul_assoc]
        _ = P := by rw [hPP, ih]
  refine ⟨max ρ₁ (α + (β - α) / 3), min ρ₂ (α + 2 * (β - α) / 3), max M₁ M₂ + 1, P,
    hαa.trans_le (le_max_right _ _), (max_lt hρ₁r har).trans (lt_min hrρ₂ hrc),
    (min_le_right _ _).trans_lt hcβ, hK, hPP, hcomm.eq,
    finiteDimensional_range_unstableProjection hT hC hb hbr hpow hfree, fun n ↦ ?_, fun n x ↦ ?_,
    fun y hy ↦ ?_⟩
  · exact (hstable n).trans (mul_le_mul
      ((le_max_left M₁ M₂).trans (le_add_of_nonneg_right zero_le_one))
      (pow_le_pow_left₀ hρ₁.le (le_max_left _ _) n) (pow_nonneg hρ₁.le n) hK.le)
  · have hx : (W ^ n * P) ((T ^ n) (P x)) = P x := by
      have h : W ^ n * P * (T ^ n * P) = P := by
        calc W ^ n * P * (T ^ n * P) = W ^ n * (P * T ^ n) * P := by simp only [mul_assoc]
          _ = W ^ n * T ^ n * (P * P) := by rw [hPTn n]; simp only [mul_assoc]
          _ = P := by rw [hPP, hinv n]
      simpa [mul_apply_eq_comp] using congrArg (fun A : X →L[ℝ] X ↦ A x) h
    have hρ₂ : 0 < ρ₂ := hr.trans hrρ₂
    calc ‖P x‖ = ‖(W ^ n * P) ((T ^ n) (P x))‖ := by rw [hx]
      _ ≤ ‖W ^ n * P‖ * ‖(T ^ n) (P x)‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (max M₁ M₂ + 1) * (min ρ₂ (α + 2 * (β - α) / 3))⁻¹ ^ n * ‖(T ^ n) (P x)‖ := by
        refine mul_le_mul_of_nonneg_right ((hunstable n).trans ?_) (norm_nonneg _)
        rw [inv_pow]
        exact mul_le_mul ((le_max_right M₁ M₂).trans (le_add_of_nonneg_right zero_le_one))
          (inv_anti₀ (pow_pos hr₂ n) (pow_le_pow_left₀ hr₂.le (min_le_left _ _) n))
          (inv_nonneg.2 (pow_nonneg hρ₂.le n)) hK.le
  · obtain ⟨z, rfl⟩ := hy
    refine ⟨W (P z), ⟨W (P z), ?_⟩, ?_⟩
    · simpa [mul_apply_eq_comp] using congrArg (fun A : X →L[ℝ] X ↦ A (P z)) hPW
    · have h1 : T (W (P z)) = P (P z) := by
        simpa [mul_apply_eq_comp] using congrArg (fun A : X →L[ℝ] X ↦ A (P z)) hTW
      have h2 : P (P z) = P z := by
        simpa [mul_apply_eq_comp] using congrArg (fun A : X →L[ℝ] X ↦ A z) hPP
      exact h1.trans h2

end Breakdown
