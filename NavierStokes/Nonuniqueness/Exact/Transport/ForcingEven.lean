/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Candidates.FiniteRank
public import NavierStokes.Nonuniqueness.Exact.Candidates.RawScaling
public import NavierStokes.Nonuniqueness.Exact.Candidates.RawSup
public import NavierStokes.Nonuniqueness.Exact.Transport.RawForcing

/-!
# The Gram form of the fields `F_j^U` of (4.83) from bounds of the rows

## Motivation

`November.EvenForcingLe` follows from a matrix above the Gram matrix of the 18 fields
`F_j^U = (φ_j^U · ∇) v̄ + (v̄ · ∇) φ_j^U` (`November.even_forcing_le_of_ldltCheck`). The field `v̄`
is the raw eigenfunction divided by its norm, a number that no computation knows exactly, and
`φ_j^U = -Φ_j`. Which inequalities on the raw fields give the quadratic form of the `F_j^U`?

## The idea

Both transports are linear in each field, so `F_j^U` is minus the raw forcing field of `Φ_j` and
the raw eigenfunction, divided by the norm of the raw eigenfunction. The square of a combination
is the square for the raw fields divided by the squared norm, and the squared norm is the
integral of `|v_raw|²`. So a lower bound `m` of that integral and the bound of the raw form from
the rows (`Exact/Transport/RawForcing.lean`) give the form of the `F_j^U`.

## Main results

All for one example, the November data.

* `forcingEven_eq`: `F_j^U = -(‖v_raw‖⁻¹ • F_j^raw)` at every point.
* `integral_norm_sq_sum_smul_forcingEven_le_of_mass`: the form of the `F_j^U` is at most `1/m`
  times the form of the raw fields.
* `integral_norm_sq_sum_smul_forcingEven_le_of_rows`: the form of the `F_j^U` from bounds of the
  rows of the period rule and a lower bound of the mass. With `q j c = cᵀ G_j c + ε_j |c|²` for
  matrices `G_j` this is the hypothesis `hV` of `even_forcing_le_of_ldltCheck` for
  `V = (4π 22³ / m) (∑ⱼ a_j G_j + (∑ⱼ (a_j ε_j + b_j t_j)) I)`.

## Relations

`forcingEven`, `vbar`, `rawNorm`, `phiEven`, `rawInverseEven` (`Exact/Candidates/`);
`CandidateCoefficients.integral_norm_sq_sum_smul_rawForcing_le_of_rows`
(`Exact/Transport/RawForcing.lean`); `lintegral_sq_eq_ofReal_integral_inner`,
`memLp_rawEigenfunction` (`Exact/Candidates/RawScaling.lean`, `Normalization.lean`);
`sqrt_le_rawNorm` (`Exact/Candidates/RawSup.lean`): `√m ≤ ‖v_raw‖` from `m ≤ ∫ |v_raw|²`. The
twin for
the residual of the eigenpair is `rawResidualBound_of_integrals`, which takes the same
hypothesis on the mass.

## What stays open

The lower bound of the mass, the bounds `q j c` of the forms of the rows, the traces `t j` and
the weights `a j`, `b j` are hypotheses: they are the certificate. The step from the quadratic
forms to an integer matrix is `form_le_of_abs_sub_stored_le` and `floorUpper`, as for (4.79).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact.November

open MeasureTheory SpectralProfile PDE.Analysis Finset
open scoped ENNReal RealInnerProductSpace

/-- **`F_j^U` is the raw forcing field divided by the norm of the raw eigenfunction, with the
sign of `φ_j^U = -Φ_j`**, at every point. The derivative of a constant multiple and of the
negative need no regularity. -/
theorem forcingEven_eq (j : Fin 18) (x : ℝ^3) :
    forcingEven j x = -(rawNorm⁻¹ • rawEigenfunction.rawForcing (rawInverseEven j) x) := by
  have hv : fderiv ℝ vbar x = rawNorm⁻¹ • fderiv ℝ rawEigenfunction.cartesianVelocity x :=
    congrFun (fderiv_const_smul_field (f := rawEigenfunction.cartesianVelocity) rawNorm⁻¹) x
  have hφ : fderiv ℝ (phiEven j) x = -fderiv ℝ (rawInverseEven j).cartesianVelocity x := by
    change fderiv ℝ (fun y ↦ -(rawInverseEven j).cartesianVelocity y) x = _
    rw [fderiv_fun_neg]
  rw [forcingEven, hv, hφ, Eigenpair.CandidateCoefficients.rawForcing]
  simp only [vbar, phiEven, smul_apply, neg_apply,
    map_neg, map_smul, smul_neg, smul_add]
  abel

/-- **The Gram form of the fields `F_j^U` from the raw fields and a lower bound of the mass.**
If `0 < m ≤ ∫ |v_raw|²`, then `∫ |∑ₖ cₖ F_k^U|² ≤ (1/m) ∫ |∑ₖ cₖ F_k^raw|²` for every `c`. -/
theorem integral_norm_sq_sum_smul_forcingEven_le_of_mass {m : ℝ} (hm : 0 < m)
    (hmass : m ≤ ∫ x, ⟪rawEigenfunction.cartesianVelocity x,
      rawEigenfunction.cartesianVelocity x⟫) (c : Fin 18 → ℝ) :
    ∫ y, ‖∑ k, c k • forcingEven k y‖ ^ 2 ≤
      1 / m * ∫ y, ‖∑ k, c k • rawEigenfunction.rawForcing (rawInverseEven k) y‖ ^ 2 := by
  have hpt : ∀ y, ‖∑ k, c k • forcingEven k y‖ ^ 2 = rawNorm⁻¹ ^ 2 *
      ‖∑ k, c k • rawEigenfunction.rawForcing (rawInverseEven k) y‖ ^ 2 := by
    intro y
    have hsum : ∑ k, c k • forcingEven k y =
        -(rawNorm⁻¹ • ∑ k, c k • rawEigenfunction.rawForcing (rawInverseEven k) y) := by
      rw [Finset.smul_sum, ← Finset.sum_neg_distrib]
      refine sum_congr rfl fun k _ ↦ ?_
      rw [forcingEven_eq, smul_neg, smul_comm]
    rw [hsum, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hm' : m ≤ rawNorm ^ 2 :=
    calc m = Real.sqrt m ^ 2 := (Real.sq_sqrt hm.le).symm
      _ ≤ rawNorm ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg m) (sqrt_le_rawNorm hmass) 2
  have hinv : rawNorm⁻¹ ^ 2 ≤ 1 / m := by
    rw [inv_pow, ← one_div]
    exact one_div_le_one_div_of_le hm hm'
  simp only [hpt]
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_right hinv (integral_nonneg fun y ↦ sq_nonneg _)

/-- **The Gram form of the fields `F_j^U` from bounds of the rows**: the hypothesis `hV` of
`even_forcing_le_of_ldltCheck` in the form of quadratic forms. The rule has `4 (H + 1) > 4832` nodes
on the period and `P ≥ 601` panels in `θ`; `q j c` bounds the form of the row `j` of the raw
fields, `t j` the trace of the part of the first column of the eigenfunction, `a j` and `b j`
the weights of the orbit, and `m` the mass of the raw eigenfunction from below. -/
theorem integral_norm_sq_sum_smul_forcingEven_le_of_rows {m : ℝ} (hm : 0 < m)
    (hmass : m ≤ ∫ x, ⟪rawEigenfunction.cartesianVelocity x,
      rawEigenfunction.cartesianVelocity x⟫) {H P : ℕ} (hN : 2416 < 2 * (H + 1))
    (hLP : 601 ≤ P) (a b t : ℕ → ℝ) (q : ℕ → (Fin 18 → ℝ) → ℝ) (ha0 : ∀ j < H, 0 ≤ a j)
    (ha : ∀ j < H, orbitPlusWeight H j + 2 * max (orbitMinusWeight H j) 0 ≤ a j)
    (hb : ∀ j < H, 8 * max (orbitMinusWeight H j) 0 ≤ b j)
    (hq : ∀ j < H, ∀ c : Fin 18 → ℝ,
      rawEigenfunction.forcingRowForm rawInverseEven 1 P (orbitNode H j) c ≤ q j c)
    (ht : ∀ j < H, rawEigenfunction.forcingRowTrace₀ rawInverseEven P (orbitNode H j) ≤ t j)
    (c : Fin 18 → ℝ) :
    ∫ y, ‖∑ k, c k • forcingEven k y‖ ^ 2 ≤
      4 * Real.pi * 22 ^ 3 / m * (∑ j ∈ range H, a j * q j c +
        (∑ j ∈ range H, b j * t j) * ∑ k, c k ^ 2) := by
  have hF : ∀ j, (rawInverseEven j).scale = rawEigenfunction.scale := fun j ↦ by
    rw [rawInverseEven_scale, rawEigenfunction_scale]
  have h1 := integral_norm_sq_sum_smul_forcingEven_le_of_mass hm hmass c
  have h2 := rawEigenfunction.integral_norm_sq_sum_smul_rawForcing_le_of_rows rawInverseEven
    rawEigenfunction_scale_pos hF (H := H) (P := P) (by omega) (by omega) a b t q ha0 ha hb hq
    ht c
  rw [rawEigenfunction_scale] at h2
  have hm0 : (0 : ℝ) ≤ 1 / m := by positivity
  calc ∫ y, ‖∑ k, c k • forcingEven k y‖ ^ 2
      ≤ 1 / m * ∫ y, ‖∑ k, c k • rawEigenfunction.rawForcing (rawInverseEven k) y‖ ^ 2 := h1
    _ ≤ 1 / m * (4 * Real.pi * 22 ^ 3 * (∑ j ∈ range H, a j * q j c +
          (∑ j ∈ range H, b j * t j) * ∑ k, c k ^ 2)) := mul_le_mul_of_nonneg_left h2 hm0
    _ = 4 * Real.pi * 22 ^ 3 / m * (∑ j ∈ range H, a j * q j c +
          (∑ j ∈ range H, b j * t j) * ∑ k, c k ^ 2) := by ring

end NavierStokes.Nonuniqueness.Exact.November
