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
# The rules for derivatives on the Fourier side

The usual rules hold for the derivatives `∂^α x` in `X`, which multiply the symbol of `x` on the
Fourier side by the monomial `Π (2πi ξ_{αₗ})`. `Breakdown.FarField.derivAlgebra_holds` proves them
as the five clauses of `DerivAlgebra`: a derivative is unique, the derivative of order zero is `x`
itself, derivatives are linear, they do not depend on the order of the index, and they compose.
`NavierStokes.Unforced.CertTorus.SmoothFieldClosed` uses it as a hypothesis of
`Breakdown.FarField.PicardDerivBoundOfCalculus`.

## Motivation

A derivative `∂^α x` of an element `x` of `X` is defined on the Fourier side: the symbol of
`x` is multiplied by the monomial `Π (2πi ξ_{αₗ})` (`IsDerivX α x y`). The regularity argument
handles many such derivatives and needs the usual rules. This module proves them. It serves
the regularity of an orbit, a step of the proof that a weak profile gives a profile, which
the chain from a cell system to the statement on the torus uses (question `unforced`).

## The idea

Each rule is an identity between symbols that holds almost everywhere. The monomial of the
empty index is `1`. The monomial does not change when the index is permuted. The monomial of
two indices put one after the other is the product of the two monomials. Uniqueness holds
because two elements of `X` with the same symbol almost everywhere are equal.

## Main results

* **all** `Breakdown.FarField.derivAlgebra_holds`: the proposition `DerivAlgebra`, with five
  clauses, for all elements of `X` and all indices `α : Fin n → Fin 3`. A derivative is
  unique. Every `x` is its own derivative of order zero. If `y = ∂^α x` and `y' = ∂^α x'`,
  then `y + c y' = ∂^α (x + c x')`. If `y = ∂^α x`, then `y = ∂^{α ∘ σ} x` for every
  permutation `σ`. If `y = ∂^α x` and `z = ∂^β y`, then `z` is the derivative of `x` for the
  index `α` followed by `β`.

The module has 4 private lemmas on the symbols.

## Relations

`Breakdown.FarField.DerivAlgebra`, `Breakdown.FarField.IsDerivX` and
`Breakdown.FarField.monoSymbol` are defined in
`NavierStokes.Unforced.CertTorus.RegularStatements`. The theorem is used in
`NavierStokes.Unforced.CertTorus.SmoothFieldClosed`, as a hypothesis of the bound for the
derivatives of the Picard iterates (`Breakdown.FarField.PicardDerivBoundOfCalculus`).

## What stays open

Nothing: the five rules are proved as stated.
-/

@[expose] public section

open MeasureTheory Filter

noncomputable section

namespace Breakdown.FarField

open Freq

private theorem symX_add_smul_ae (x x' : X) (c : ℝ) :
    symX (x + c • x') =ᵐ[volume] fun ξ => symX x ξ + c • symX x' ξ := by
  unfold symX
  rw [Submodule.coe_add, Submodule.coe_smul]
  filter_upwards [Lp.coeFn_add (x : L2C) (c • (x' : L2C)), Lp.coeFn_smul c (x' : L2C)] with ξ h1 h2
  rw [h1, Pi.add_apply, h2, Pi.smul_apply]

private theorem monoSymbol_fin_zero (α : Fin 0 → Fin 3) (ξ : Space) : monoSymbol α ξ = 1 := by
  simp [monoSymbol]

private theorem monoSymbol_comp_perm {n : ℕ} (α : Fin n → Fin 3) (σ : Equiv.Perm (Fin n)) (ξ : Space) :
    monoSymbol (α ∘ σ) ξ = monoSymbol α ξ := by
  unfold monoSymbol
  exact Equiv.prod_comp σ (fun i => (((2 * Real.pi * ξ (α i) : ℝ) : ℂ) * Complex.I))

private theorem monoSymbol_append {m n : ℕ} (α : Fin m → Fin 3) (β : Fin n → Fin 3) (ξ : Space) :
    monoSymbol (Fin.append α β) ξ = monoSymbol α ξ * monoSymbol β ξ := by
  unfold monoSymbol
  rw [Fin.prod_univ_add]
  simp [Fin.append_left, Fin.append_right]

/-- The proposition `DerivAlgebra`: five rules for `IsDerivX α x y`, read `y = ∂^α x`, with `x`, `y`
in `X` and `α : Fin n → Fin 3`. A derivative is unique, every `x` is its own derivative of order
zero, and `y + c y' = ∂^α (x + c x')` if `y = ∂^α x` and `y' = ∂^α x'`. If `y = ∂^α x`, then
`y = ∂^{α ∘ σ} x` for every permutation `σ`, and if also `z = ∂^β y`, then `z` is the derivative of
`x` for the index `Fin.append α β`. -/
theorem derivAlgebra_holds : DerivAlgebra := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n α x y y' hy hy'
    unfold IsDerivX at hy hy'
    apply Subtype.ext
    apply Lp.ext
    filter_upwards [hy, hy'] with ξ h h'
    exact h.trans h'.symm
  · intro α x
    unfold IsDerivX
    exact Filter.Eventually.of_forall fun ξ => by rw [monoSymbol_fin_zero, one_smul]
  · intro n α x y x' y' c hy hy'
    unfold IsDerivX at hy hy' ⊢
    filter_upwards [symX_add_smul_ae x x' c, symX_add_smul_ae y y' c, hy, hy'] with ξ h1 h2 h3 h4
    rw [h2, h1, h3, h4, smul_add, smul_comm (monoSymbol α ξ) c]
  · intro n α σ x y hy
    unfold IsDerivX at hy ⊢
    filter_upwards [hy] with ξ h
    rw [h, monoSymbol_comp_perm]
  · intro m n α β x y z hy hz
    unfold IsDerivX at hy hz ⊢
    filter_upwards [hy, hz] with ξ h1 h2
    rw [h2, h1, smul_smul, monoSymbol_append, mul_comm]

end Breakdown.FarField
