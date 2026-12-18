/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertTorus.RegularStatements
public import PDE.Analysis.Complex.Definitions

/-!
# A homogeneous Sobolev norm is finite exactly when the derivatives of that order exist

For `x` in `X`, the homogeneous Sobolev norm `homSob n x = ∫ |ξ|^{2n} |symX x ξ|² dξ` is finite
exactly when all derivatives `∂^α x` of order `n` exist in `X`.
`Breakdown.FarField.derivSobolev_holds` proves the proposition `DerivSobolev`: if `homSob n x` is
finite, every derivative of order `n` exists, and if each has norm at most `B`, then
`homSob n x ≤ C B²` with `C = 3ⁿ (2π)^{-2n}`. `NavierStokes.Unforced.CertTorus.SmoothFieldClosed`
uses it as a hypothesis of `Breakdown.FarField.MildSmoothingOfLocalGain`.

## Motivation

The regularity of a mild solution is measured in two ways: by the homogeneous Sobolev norms
`homSob n x = ∫ |ξ|^{2n} |symX x ξ|² dξ`, and by the existence in `X` of the derivatives
`∂^α x` of order `n`. The local argument works with derivatives, the global statement with
norms. This module links the two, the proposition `DerivSobolev`. It serves the regularity of
an orbit in the proof that a weak profile gives a profile, on the way from a cell system to
the statement on the torus (question `unforced`).

## The idea

The sum over all indices `α` of length `n` of the squares `|m_α(ξ)|²` of the monomials is
`(2π)^{2n} |ξ|^{2n}`. Hence `homSob n x = (2π)^{-2n} Σ_α ∫ |m_α symX x|²`. If the norm is
finite, every `m_α symX x` is square integrable. It satisfies the two conditions of the
subspace of `X`, because `conj m_α(-ξ) = m_α(ξ)` and a scalar factor keeps the condition
`ξ · f(ξ) = 0`. So it is the symbol of the derivative `∂^α x`. In the other direction, if
each of the `3ⁿ` derivatives has norm at most `B`, the sum is at most `3ⁿ B²`.

## Main results

* **all** `Breakdown.FarField.derivSobolev_holds`: the proposition `DerivSobolev`. For each
  `n` there is `C` such that for every `x` in `X`: if `homSob n x` is finite, every derivative
  of order `n` exists; and if every derivative of order `n` exists with norm at most `B`, then
  `homSob n x ≤ C B²`.
* **general lemma** `Breakdown.FarField.Internal.MonoSymbolCalculus.sum_norm_monoSymbol_sq`:
  `Σ_α ‖monoSymbol α ξ‖² = (2π)^{2n} ‖ξ‖^{2n}`, the sum over `α : Fin n → Fin 3`.
* **all** `Breakdown.FarField.Internal.MonoSymbolCalculus.homSob_eq_sum`:
  `homSob n x = (2π)^{-2n} Σ_α ∫ ‖monoSymbol α ξ · symX x ξ‖² dξ`.
* **all** `Breakdown.FarField.Internal.MonoSymbolCalculus.exists_deriv`: if `homSob n x` is
  finite, then `∂^α x` exists for every `α` of length `n`.
* **all** `Breakdown.FarField.Internal.MonoSymbolCalculus.memLp_monoSymbol_smul`,
  `Breakdown.FarField.Internal.MonoSymbolCalculus.monoSymbol_smul_mem_sig`: under the same
  hypothesis `monoSymbol α · symX x` is square integrable, and an element of `L²` with this
  symbol lies in `Sig`.

There are 8 further lemmas on the monomial.

## Relations

`Breakdown.FarField.DerivSobolev` and `Breakdown.FarField.homSob` are defined in
`NavierStokes.Unforced.CertTorus.RegularStatements`. The theorem is used in
`NavierStokes.Unforced.CertTorus.SmoothFieldClosed`, as a hypothesis of
`Breakdown.FarField.MildSmoothingOfLocalGain`.

## What stays open

Nothing: the equivalence is proved for every element of `X` and every order.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set Real Filter
open scoped ENNReal

noncomputable section

namespace Breakdown.FarField

open Freq SmoothFlow

namespace Internal.MonoSymbolCalculus

theorem norm_monoSymbol_sq {n : ℕ} (α : Fin n → Fin 3) (ξ : Space) :
    ‖monoSymbol α ξ‖ ^ 2 = ∏ i, (2 * π * ξ (α i)) ^ 2 := by
  rw [monoSymbol, norm_prod, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- `Σ_α ‖monoSymbol α ξ‖² = (2π)^{2n} ‖ξ‖^{2n}`, the sum over `α : Fin n → Fin 3`. -/
theorem sum_norm_monoSymbol_sq (n : ℕ) (ξ : Space) :
    ∑ α : Fin n → Fin 3, ‖monoSymbol α ξ‖ ^ 2 = (2 * π) ^ (2 * n) * ‖ξ‖ ^ (2 * n) := by
  simp_rw [norm_monoSymbol_sq]
  rw [← Fintype.prod_sum (fun (_ : Fin n) (j : Fin 3) => (2 * π * ξ j) ^ 2), Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, pow_mul, pow_mul, ← mul_pow]
  congr 1
  rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Real.norm_eq_abs, sq_abs, mul_pow]

theorem norm_monoSymbol_sq_le {n : ℕ} (α : Fin n → Fin 3) (ξ : Space) :
    ‖monoSymbol α ξ‖ ^ 2 ≤ (2 * π) ^ (2 * n) * ‖ξ‖ ^ (2 * n) := by
  rw [← sum_norm_monoSymbol_sq]
  exact Finset.single_le_sum (f := fun β : Fin n → Fin 3 => ‖monoSymbol β ξ‖ ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ α)

theorem memLp_monoSymbol_smul {n : ℕ} (α : Fin n → Fin 3) (x : X) (hx : homSob n x < ⊤) :
    MemLp (fun ξ => monoSymbol α ξ • symX x ξ) 2 volume := by
  have hg : AEStronglyMeasurable (symX x) volume := (Lp.aestronglyMeasurable (x : L2C))
  have hm : AEStronglyMeasurable (fun ξ => monoSymbol α ξ • symX x ξ) volume :=
    (continuous_monoSymbol α).aestronglyMeasurable.smul hg
  refine (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 ?_
  rw [eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top hm]
  suffices key : ∫⁻ ξ, ‖monoSymbol α ξ • symX x ξ‖ₑ ^ (2 : ℕ) < ⊤ by simpa using key
  have hle : ∀ ξ, ‖monoSymbol α ξ • symX x ξ‖ₑ ^ 2 ≤
      ENNReal.ofReal ((2 * π) ^ (2 * n)) * (ENNReal.ofReal (‖ξ‖ ^ (2 * n)) * ‖symX x ξ‖ₑ ^ 2) := by
    intro ξ
    rw [eNorm_smul, mul_pow, ← mul_assoc, ← ofReal_norm (monoSymbol α ξ),
      ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
    gcongr
    exact norm_monoSymbol_sq_le α ξ
  calc ∫⁻ ξ, ‖monoSymbol α ξ • symX x ξ‖ₑ ^ 2
      ≤ ∫⁻ ξ, ENNReal.ofReal ((2 * π) ^ (2 * n)) *
          (ENNReal.ofReal (‖ξ‖ ^ (2 * n)) * ‖symX x ξ‖ₑ ^ 2) := lintegral_mono hle
    _ = ENNReal.ofReal ((2 * π) ^ (2 * n)) * homSob n x := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        rfl
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hx

theorem monoSymbol_smul_mem_sig {n : ℕ} (α : Fin n → Fin 3) (x : X) (y : L2C)
    (hy : (y : Space → Coef) =ᵐ[volume] fun ξ => monoSymbol α ξ • symX x ξ) : y ∈ Sig := by
  have hx := (Freq.Internal.H1Consistency.mem_sig_iff (x : L2C)).1 x.2
  rw [Freq.Internal.H1Consistency.mem_sig_iff]
  obtain ⟨h1, h2⟩ := hx
  constructor
  · apply Lp.ext
    have hr := Freq.reflConj_ae Breakdown.Freq.fieldOpRealized (x : L2C)
    rw [h1] at hr
    filter_upwards [Freq.reflConj_ae Breakdown.Freq.fieldOpRealized y,
      ae_comp_neg hy, hr, hy] with ξ e1 e2 e3 e4
    rw [e1, e2, e4, conjVec_smul, conj_monoSymbol_neg]
    unfold symX
    rw [← e3]
  · apply Lp.ext
    have hl := Freq.longitudinal_ae Breakdown.Freq.fieldOpRealized (x : L2C)
    rw [h2] at hl
    filter_upwards [Freq.longitudinal_ae Breakdown.Freq.fieldOpRealized y, hy, hl,
      Lp.coeFn_zero Coef 2 (volume : Measure Space)] with ξ e1 e2 e3 e4
    rw [e1, e2, Freq.longitudinal_smul_comm, e4]
    unfold symX
    rw [← e3, e4]
    simp

/-- If `homSob n x` is finite, then `∂^α x` exists for every `α` of length `n`: there is `y` with
`IsDerivX α x y`. -/
theorem exists_deriv {n : ℕ} (α : Fin n → Fin 3) (x : X) (hx : homSob n x < ⊤) :
    ∃ y, IsDerivX α x y := by
  have hf := memLp_monoSymbol_smul α x hx
  refine ⟨⟨hf.toLp _, monoSymbol_smul_mem_sig α x _ hf.coeFn_toLp⟩, ?_⟩
  exact hf.coeFn_toLp

theorem weight_mul_eq_sum (n : ℕ) (ξ : Space) (z : Coef) :
    ENNReal.ofReal (‖ξ‖ ^ (2 * n)) * ‖z‖ₑ ^ 2 = ENNReal.ofReal (((2 * π) ^ (2 * n))⁻¹) *
      ∑ α : Fin n → Fin 3, ‖monoSymbol α ξ • z‖ₑ ^ 2 := by
  have hK : (0 : ℝ) < (2 * π) ^ (2 * n) := by positivity
  have hs : ∑ α : Fin n → Fin 3, ‖monoSymbol α ξ • z‖ₑ ^ 2 =
      ENNReal.ofReal ((2 * π) ^ (2 * n) * ‖ξ‖ ^ (2 * n)) * ‖z‖ₑ ^ 2 := by
    rw [← sum_norm_monoSymbol_sq, ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _),
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [eNorm_smul, mul_pow, ← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
  rw [hs, ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 hK.le), ← mul_assoc,
    inv_mul_cancel₀ hK.ne', one_mul]

/-- `homSob n x = (2π)^{-2n} Σ_α ∫ ‖monoSymbol α ξ · symX x ξ‖² dξ`, the sum over
`α : Fin n → Fin 3`. -/
theorem homSob_eq_sum (n : ℕ) (x : X) :
    homSob n x = ENNReal.ofReal (((2 * π) ^ (2 * n))⁻¹) *
      ∑ α : Fin n → Fin 3, ∫⁻ ξ, ‖monoSymbol α ξ • symX x ξ‖ₑ ^ 2 := by
  have hg : AEStronglyMeasurable (symX x) volume := (Lp.aestronglyMeasurable (x : L2C))
  have e : homSob n x = ∫⁻ ξ, ENNReal.ofReal (((2 * π) ^ (2 * n))⁻¹) *
      ∑ α : Fin n → Fin 3, ‖monoSymbol α ξ • symX x ξ‖ₑ ^ 2 :=
    lintegral_congr fun ξ => weight_mul_eq_sum n ξ (symX x ξ)
  have hmeas : ∀ α : Fin n → Fin 3,
      AEMeasurable (fun ξ => ‖monoSymbol α ξ • symX x ξ‖ₑ ^ 2) volume := fun α =>
    ((continuous_monoSymbol α).aestronglyMeasurable.smul hg).eNorm.pow_const 2
  rw [e, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  exact lintegral_finsetSum' _ fun α _ => hmeas α

end Internal.MonoSymbolCalculus

open Internal.MonoSymbolCalculus in
/-- The proposition `DerivSobolev`. For each `n` there is `C` such that for every `x` in `X`: if
`homSob n x` is finite, every derivative of order `n` exists; and if every derivative of order `n`
exists with norm at most `B`, then `homSob n x ≤ C B²`. -/
theorem derivSobolev_holds : DerivSobolev := by
  intro n
  refine ⟨((2 * π) ^ (2 * n))⁻¹ * 3 ^ n, fun x => ⟨fun hx α => exists_deriv α x hx, fun B hB => ?_⟩⟩
  have hK : (0 : ℝ) ≤ ((2 * π) ^ (2 * n))⁻¹ := by positivity
  have hterm : ∀ α : Fin n → Fin 3, ∫⁻ ξ, ‖monoSymbol α ξ • symX x ξ‖ₑ ^ 2 ≤ ENNReal.ofReal (B ^ 2) := by
    intro α
    obtain ⟨y, hy, hyB⟩ := hB α
    have e : ∫⁻ ξ, ‖monoSymbol α ξ • symX x ξ‖ₑ ^ 2 = ∫⁻ ξ, ‖symX y ξ‖ₑ ^ 2 :=
      lintegral_congr_ae (hy.mono fun ξ h => by simp only [h])
    rw [e, symX, Freq.lintegral_enorm_sq]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) hyB 2)
  rw [homSob_eq_sum]
  calc ENNReal.ofReal (((2 * π) ^ (2 * n))⁻¹) * ∑ α : Fin n → Fin 3, ∫⁻ ξ, ‖monoSymbol α ξ • symX x ξ‖ₑ ^ 2
      ≤ ENNReal.ofReal (((2 * π) ^ (2 * n))⁻¹) * ∑ _α : Fin n → Fin 3, ENNReal.ofReal (B ^ 2) := by
        gcongr with α
        exact hterm α
    _ = ENNReal.ofReal (((2 * π) ^ (2 * n))⁻¹ * 3 ^ n * B ^ 2) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
          nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul hK]
        push_cast
        ring_nf

end Breakdown.FarField
