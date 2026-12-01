/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertTorus.RegularStatements
public import NavierStokes.Unforced.FreqTr.Heat
public import NavierStokes.Unforced.FreqTr.H1Consistency
public import PDE.Analysis.Complex.Definitions
public import PDE.Analysis.Scalar.Powers

/-!
# The heat flow commutes with derivatives and gains `n` derivatives at the rate `t^{-n/2}`

On `X`, the heat flow `heatX t` commutes with the derivatives defined on the Fourier side, and for
`t > 0` it produces derivatives of every order `n`, with norm at most `C t^{-n/2} ‖x‖`.
`Breakdown.FarField.derivHeat_holds` proves both facts, the proposition `DerivHeat`, with `C = n!`
from the bound `rⁿ e^{-t r²} ≤ n! t^{-n/2}`. `NavierStokes.Unforced.CertTorus.SmoothFieldClosed`
uses it as a hypothesis of `Breakdown.FarField.PicardDerivBoundOfCalculus`.

## Motivation

A mild solution is the heat flow of its datum plus a Duhamel integral. To bound its
derivatives the proof needs two facts about the heat flow `heatX t` on `X`: it commutes with
derivatives, and for `t > 0` it produces derivatives of every order, with a norm that grows
like `t^{-n/2}`. This is the proposition `DerivHeat`. It serves the regularity of an orbit in
the proof that a weak profile gives a profile, on the way from a cell system to the statement
on the torus (question `unforced`).

## The idea

On the Fourier side `heatX t` multiplies the symbol by `e^{-4π²t|ξ|²}` and a derivative
multiplies it by a monomial of degree `n`. Scalar multipliers commute, which is the first
fact. For the second, `rⁿ e^{-t r²} ≤ n! t^{-n/2}` for `r ≥ 0` and `t > 0`. With `r = 2π|ξ|`
the product of the monomial and the heat factor is a bounded continuous symbol. It defines a
bounded operator on `L²` of norm at most `n! t^{-n/2}`. The symbol `c` satisfies
`conj c(-ξ) = c(ξ)`, so the operator keeps the subspace of `X`.

## Main results

* **all** `Breakdown.FarField.derivHeat_holds`: the proposition `DerivHeat`. First, if
  `y = ∂^α x`, then `heatX t y = ∂^α (heatX t x)` for every real `t`. Second, for each `n`
  there is `C` such that for every index `α` of length `n`, every `t > 0` and every `x`, the
  derivative `∂^α (heatX t x)` exists with norm at most `C t^{-n/2} ‖x‖`.
* **all** `Breakdown.FarField.Internal.DerivHeat.heat_comm_deriv`,
  `Breakdown.FarField.Internal.DerivHeat.heat_deriv_exists`: the two facts; the second with
  the constant `n!`.
* **general lemma** `Breakdown.FarField.Internal.DerivHeat.heatSymbol_bound`: for `t > 0`, the norm
  of `monoSymbol α ξ · heatFactor t ξ` is at most `n! t^{-n/2}`.
* **all** `Breakdown.FarField.Internal.DerivHeat.heat_symX`: the symbol of `heatX t x` is
  `heatFactor t ξ · symX x ξ` for almost every `ξ`.
* **general lemma** `Breakdown.FarField.Internal.DerivHeat.mem_sig_of_symbol`: given
  `FieldOpRealized`, if `s` lies in `Sig` and `conj c(-ξ) = c(ξ)`, an element of `L²` equal to
  `c · s` almost everywhere lies in `Sig`.
* **definition** `Breakdown.FarField.Internal.DerivHeat.heatDerivL2`: the operator on `L²`
  with the symbol `monoSymbol α ξ · heatFactor t ξ`.

There are 13 further declarations: properties of the monomial and of this operator.

## Relations

`Breakdown.FarField.DerivHeat` is defined in
`NavierStokes.Unforced.CertTorus.RegularStatements`. The proof uses the heat flow of
`NavierStokes.Unforced.FreqTr.Heat` and `NavierStokes.Unforced.FreqTr.H1Consistency`. The
theorem is used in `NavierStokes.Unforced.CertTorus.SmoothFieldClosed`, as a hypothesis of
`Breakdown.FarField.PicardDerivBoundOfCalculus`.

The module uses the shared lemmas `PDE.Analysis.pow_mul_exp_neg_mul_sq_le` of
`PDE.Analysis.Scalar.Powers`.

## What stays open

Nothing: the two facts are proved for every element of `X`.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set Real Filter
open scoped ENNReal Nat

noncomputable section

namespace Breakdown.FarField

open Freq

namespace Internal.DerivHeat

/-- If `FieldOpRealized` holds, `s` lies in `Sig` and `conj c(-ξ) = c(ξ)`, then an element of `L²`
equal to `c · s` almost everywhere lies in `Sig`. -/
theorem mem_sig_of_symbol (h1 : FieldOpRealized) {s h : L2C} (hs : s ∈ Sig) (c : Space → ℂ)
    (hc : ∀ ξ, starRingEnd ℂ (c (-ξ)) = c ξ)
    (hh : (h : Space → Coef) =ᵐ[volume] fun ξ => c ξ • s ξ) : h ∈ Sig := by
  rw [Freq.Internal.H1Consistency.mem_sig_iff] at hs ⊢
  obtain ⟨hs1, hs2⟩ := hs
  constructor
  · apply Lp.ext
    have hsr := Freq.reflConj_ae h1 s
    rw [hs1] at hsr
    filter_upwards [Freq.reflConj_ae h1 h,
      ae_comp_neg hh, hsr, hh] with ξ e1 e2 e3 e4
    rw [e1, e2, e4, conjVec_smul, hc, e3]
  · apply Lp.ext
    have hsl := Freq.longitudinal_ae h1 s
    rw [hs2] at hsl
    filter_upwards [Freq.longitudinal_ae h1 h, hh, hsl,
      Lp.coeFn_zero Coef 2 (volume : Measure Space)] with ξ e1 e2 e3 e4
    rw [e1, e2, Freq.longitudinal_smul_comm, ← e3, e4]
    simp

theorem norm_monoSymbol_le {n : ℕ} (α : Fin n → Fin 3) (ξ : Space) :
    ‖monoSymbol α ξ‖ ≤ (2 * π * ‖ξ‖) ^ n := by
  unfold monoSymbol
  rw [norm_prod]
  calc ∏ i, ‖(((2 * π * ξ (α i) : ℝ) : ℂ) * Complex.I)‖ ≤ ∏ _i : Fin n, (2 * π * ‖ξ‖) := by
        refine Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => ?_
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
          abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
        have hk : |ξ (α i)| ≤ ‖ξ‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ξ (α i)
        exact mul_le_mul_of_nonneg_left hk (by positivity)
    _ = (2 * π * ‖ξ‖) ^ n := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- For `t > 0` and an index `α` of length `n`, the norm of `monoSymbol α ξ · heatFactor t ξ` is at
most `n! t^{-n/2}`. -/
theorem heatSymbol_bound {n : ℕ} (α : Fin n → Fin 3) {t : ℝ} (ht : 0 < t) (ξ : Space) :
    ‖monoSymbol α ξ * ((heatFactor t ξ : ℝ) : ℂ)‖ ≤ (n ! : ℝ) * t ^ (-((n : ℝ) / 2)) := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Freq.heatFactor_pos t ξ)]
  have e : heatFactor t ξ = Real.exp (-(t * (2 * π * ‖ξ‖) ^ 2)) := by
    unfold heatFactor
    rw [max_eq_left ht.le]
    congr 1
    ring
  rw [e]
  calc ‖monoSymbol α ξ‖ * Real.exp (-(t * (2 * π * ‖ξ‖) ^ 2))
      ≤ (2 * π * ‖ξ‖) ^ n * Real.exp (-(t * (2 * π * ‖ξ‖) ^ 2)) := by
        gcongr
        exact norm_monoSymbol_le α ξ
    _ ≤ _ := pow_mul_exp_neg_mul_sq_le n ht (by positivity)

/-- The symbol of `heatX t x` is `heatFactor t ξ · symX x ξ` for almost every `ξ`. -/
theorem heat_symX (t : ℝ) (x : X) :
    ∀ᵐ ξ ∂volume, symX (heatX t x) ξ = heatFactor t ξ • symX x ξ := by
  unfold symX
  rw [Freq.Internal.Heat.heatX_coe Breakdown.Freq.fieldOpRealized]
  exact Freq.Internal.Heat.heat_ae Breakdown.Freq.fieldOpRealized t x

theorem heat_comm_deriv {n : ℕ} (α : Fin n → Fin 3) (t : ℝ) (x y : X) (h : IsDerivX α x y) :
    IsDerivX α (heatX t x) (heatX t y) := by
  unfold IsDerivX at h ⊢
  filter_upwards [h, heat_symX t x, heat_symX t y] with ξ e1 e2 e3
  rw [e3, e2, e1, smul_comm]

def heatDerivSymbol {n : ℕ} (α : Fin n → Fin 3) (t : ℝ) (ξ : Space) : ℂ :=
  monoSymbol α ξ * ((heatFactor t ξ : ℝ) : ℂ)

theorem continuous_heatDerivSymbol {n : ℕ} (α : Fin n → Fin 3) (t : ℝ) :
    Continuous (heatDerivSymbol α t) :=
  (continuous_monoSymbol α).mul
    (Complex.continuous_ofReal.comp (Freq.continuous_heatFactor t))

theorem conj_heatDerivSymbol_neg {n : ℕ} (α : Fin n → Fin 3) (t : ℝ) (ξ : Space) :
    starRingEnd ℂ (heatDerivSymbol α t (-ξ)) = heatDerivSymbol α t ξ := by
  unfold heatDerivSymbol
  rw [map_mul, conj_monoSymbol_neg, Complex.conj_ofReal]
  unfold heatFactor
  rw [norm_neg]

theorem symbol_realized (c : Space → ℂ) (hc : Continuous c) (K : ℝ) (hb : ∀ ξ, ‖c ξ‖ ≤ K)
    (f : L2C) :
    (fieldOp id (fun ξ => cmul (c ξ)) f : Space → Coef) =ᵐ[volume] fun ξ => c ξ • f ξ :=
  Breakdown.Freq.fieldOpRealized (ContinuousLinearEquiv.refl ℝ Space) (fun ξ => cmul (c ξ)) K
    (Freq.continuous_cmul.comp hc).aestronglyMeasurable
    (fun ξ => (Freq.norm_cmul_le _).trans (hb ξ)) f

/-- The operator on `L²` with the symbol `monoSymbol α ξ · heatFactor t ξ`. -/
def heatDerivL2 {n : ℕ} (α : Fin n → Fin 3) (t : ℝ) : L2C →L[ℝ] L2C :=
  fieldOp id (fun ξ => cmul (heatDerivSymbol α t ξ))

theorem heatDerivL2_ae {n : ℕ} (α : Fin n → Fin 3) {t : ℝ} (ht : 0 < t) (f : L2C) :
    (heatDerivL2 α t f : Space → Coef) =ᵐ[volume] fun ξ => heatDerivSymbol α t ξ • f ξ :=
  symbol_realized _ (continuous_heatDerivSymbol α t) _ (fun ξ => heatSymbol_bound α ht ξ) f

theorem heatDerivL2_mem {n : ℕ} (α : Fin n → Fin 3) {t : ℝ} (ht : 0 < t) (x : X) :
    heatDerivL2 α t (x : L2C) ∈ Sig :=
  mem_sig_of_symbol Breakdown.Freq.fieldOpRealized x.2 _ (conj_heatDerivSymbol_neg α t)
    (heatDerivL2_ae α ht (x : L2C))

theorem heatDerivL2_isDeriv {n : ℕ} (α : Fin n → Fin 3) {t : ℝ} (ht : 0 < t) (x : X) :
    IsDerivX α (heatX t x) ⟨heatDerivL2 α t (x : L2C), heatDerivL2_mem α ht x⟩ := by
  unfold IsDerivX
  have e0 : symX (⟨heatDerivL2 α t (x : L2C), heatDerivL2_mem α ht x⟩ : X) =
      ((heatDerivL2 α t (x : L2C) : L2C) : Space → Coef) := rfl
  rw [e0]
  filter_upwards [heatDerivL2_ae α ht (x : L2C), heat_symX t x] with ξ e1 e2
  rw [e1, e2, heatDerivSymbol, mul_smul, Complex.coe_smul]
  rfl

theorem heatDerivL2_norm {n : ℕ} (α : Fin n → Fin 3) {t : ℝ} (ht : 0 < t) (x : X) :
    ‖heatDerivL2 α t (x : L2C)‖ ≤ (n ! : ℝ) * t ^ (-((n : ℝ) / 2)) * ‖(x : L2C)‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [heatDerivL2_ae α ht (x : L2C)] with ξ e
  rw [e, norm_smul]
  exact mul_le_mul_of_nonneg_right (heatSymbol_bound α ht ξ) (norm_nonneg _)

/-- For `t > 0`, each derivative `∂^α (heatX t x)` of order `n` exists in `X`, with norm at most
`n! t^{-n/2} ‖x‖`. The proof gives it explicitly as `heatDerivL2 α t` applied to `x`, the operator
on `L²` with the symbol `monoSymbol α ξ · heatFactor t ξ`: it lies in the subspace `Sig` by
`Breakdown.FarField.Internal.DerivHeat.heatDerivL2_mem`, it is the derivative by
`Breakdown.FarField.Internal.DerivHeat.heatDerivL2_isDeriv`, and its norm is bounded by
`Breakdown.FarField.Internal.DerivHeat.heatDerivL2_norm`. -/
theorem heat_deriv_exists {n : ℕ} (α : Fin n → Fin 3) {t : ℝ} (ht : 0 < t) (x : X) :
    ∃ y, IsDerivX α (heatX t x) y ∧ ‖y‖ ≤ (n ! : ℝ) * t ^ (-((n : ℝ) / 2)) * ‖x‖ :=
  ⟨⟨heatDerivL2 α t (x : L2C), heatDerivL2_mem α ht x⟩, heatDerivL2_isDeriv α ht x,
    heatDerivL2_norm α ht x⟩

end Internal.DerivHeat

open Internal.DerivHeat in
/-- The heat flow `heatX t` commutes with derivatives in `X`, and for `t > 0` it gains `n` of them
at the rate `t^{-n/2}`. This is the proposition `DerivHeat`: if `y = ∂^α x`, then
`heatX t y = ∂^α (heatX t x)` for every real `t`, and for each `n` there is `C` such that
`∂^α (heatX t x)` exists with norm at most `C t^{-n/2} ‖x‖` for every `α` of length `n`, every
`t > 0` and every `x`. The proof pairs `Breakdown.FarField.Internal.DerivHeat.heat_comm_deriv` with
`Breakdown.FarField.Internal.DerivHeat.heat_deriv_exists`, taking `C = n!`. -/
theorem derivHeat_holds : DerivHeat :=
  ⟨fun _ α t x y h => heat_comm_deriv α t x y h,
    fun n => ⟨(n ! : ℝ), fun α _t ht x => heat_deriv_exists α ht x⟩⟩

end Breakdown.FarField
