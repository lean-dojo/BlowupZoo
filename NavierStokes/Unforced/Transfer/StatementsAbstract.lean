/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Transfer.StatementsDefs

/-!
# Statements of the transfer argument that do not mention a framework

## Motivation

Four steps of the transfer theorem are facts about bounded operators on Banach spaces
(question `unforced`). This module states them as propositions, so that their proofs and
the proof of the transfer theorem do not import each other.

## The idea

The linearized problem along the orbit is a recursion over the steps of self-similar time,
with step operators `A n`, a free evolution `Γ`, an end map `Ev` and a weight `θ`. The
discrete dichotomy says when a forced linear recursion with a fixed operator has bounded
solutions. The periodic inverse turns a dichotomy of the map over one period into a bounded
right inverse of the sequence problem. The contraction statement solves the quadratic
sequence problem for small data, given the right inverse. The section statement moves the
correction of the initial value into a dense subspace.

## Main results

The module has only definitions.

* **definition** `Breakdown.DiscreteDichotomyStatement`: for a bounded operator `M` with a
  commuting projection `Pu`, decay `‖Mⁿ (1 - Pu)‖ ≤ K r₁ⁿ`, growth
  `‖Pu x‖ ≤ K r₂⁻ⁿ ‖Mⁿ Pu x‖`, `M` onto on the range of `Pu` and `r₁ < Θ < r₂`, there is a
  bounded linear map `U` into the range of `Pu` such that the recursion
  `x (n+1) = Θ⁻¹ (M (x n) + c n)` with `Pu (x 0) = U c` is bounded by a multiple of
  `‖x 0‖ + ‖c‖`.
* **definition** `Breakdown.PeriodicInverseStatement`: for step operators whose step maps
  repeat after `k` steps up to conjugation by an isometry, and a dichotomy of the map over
  `k` steps with `r₁ < θᵏ < r₂`, the sequence problem has a bounded right inverse whose
  first component lies in the range of the projection.
* **definition** `Breakdown.ContractionStatement`: given such a right inverse and
  `0 < θ ≤ 1`, the sequence problem with the right side `θⁿ N(z n, z n)` has a solution for
  every small `ξ`, with a parameter `e` of size at most `C₁ ‖ξ‖`.
* **definition** `Breakdown.SectionStatement`: a projection of finite rank has a section `J`
  with `Pu J = Pu` and values in a given dense subspace.

## Relations

The module uses `Breakdown.stepMap`, `Breakdown.iterProd` and `Breakdown.orbitSeq` of
`NavierStokes.Unforced.Transfer.StatementsDefs`. The statements are proved by
`Breakdown.discreteDichotomy`, `Breakdown.periodicInverse_of`, `Breakdown.contraction` and
`Breakdown.exists_section`. `Breakdown.stepData_of` and `Breakdown.transferHolds_of` take them
as hypotheses.

## What stays open

The module proves nothing. The four statements are proved in the folder without further
hypotheses, except that the periodic inverse is derived from the discrete dichotomy.
-/

@[expose] public section

open scoped ENNReal

noncomputable section

namespace Breakdown

/-- The proposition that a forced recursion with a dichotomy stays bounded for one choice of the
unstable part of its initial value. Let `M` be a bounded operator on a Banach space with a commuting
projection `Pu`, decay `‖Mⁿ (1 - Pu)‖ ≤ K r₁ⁿ`, growth `‖Pu x‖ ≤ K r₂⁻ⁿ ‖Mⁿ Pu x‖`, `M` onto on the
range of `Pu`, and `0 ≤ r₁ < Θ < r₂`. Then there are a bounded linear `U` from bounded sequences
into the range of `Pu` and `K'` with `‖xₙ‖ ≤ K' (‖x₀‖ + ‖c‖)` for all `n` whenever
`xₙ₊₁ = Θ⁻¹ (M xₙ + cₙ)` and `Pu x₀ = U c`. -/
def DiscreteDichotomyStatement : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (M Pu : E →L[ℝ] E) (K r₁ r₂ Θ : ℝ), Pu * Pu = Pu → Pu * M = M * Pu → 0 ≤ r₁ → r₁ < Θ → Θ < r₂ →
    (∀ n : ℕ, ‖M ^ n * (1 - Pu)‖ ≤ K * r₁ ^ n) →
    (∀ (n : ℕ) (x : E), ‖Pu x‖ ≤ K * r₂⁻¹ ^ n * ‖(M ^ n) (Pu x)‖) →
    (∀ y ∈ LinearMap.range (Pu : E →ₗ[ℝ] E), ∃ x ∈ LinearMap.range (Pu : E →ₗ[ℝ] E), M x = y) →
    ∃ (U : lp (fun _ : ℕ => E) ∞ →L[ℝ] E) (K' : ℝ), (∀ c, Pu (U c) = U c) ∧
      ∀ (c : lp (fun _ : ℕ => E) ∞) (x₀ : E), Pu x₀ = U c →
        ∀ n, ‖orbitSeq M Θ (fun m => c m) x₀ n‖ ≤ K' * (‖x₀‖ + ‖c‖)

/-- The proposition that a dichotomy of the map over one period gives a bounded right inverse of the
linear sequence problem. Assume `k > 0`, `θ > 0`, the `1 - Aₙ` have inverses bounded by `Cinv`, the
step maps `Φₙ = stepMap A Γ Ev n` satisfy `Φₙ₊ₖ = ρ Φₙ ρ⁻¹` for an isometry `ρ`, and
`M = ρ⁻¹ * iterProd Φ k` has the dichotomy of `DiscreteDichotomyStatement` with a projection `Pu`
and `Θ = θ ^ k`, where `Pu * J = Pu`. Then the sequence problem `zₙ - Aₙ zₙ - θ⁻¹ Γ (Ev zₙ₋₁) = gₙ`,
with `Γ (J e)` as the last term for `n = 0`, has a bounded right inverse `g ↦ (e, z)` with `e` in
the range of `Pu`. -/
def PeriodicInverseStatement : Prop :=
  ∀ (X Y : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (k : ℕ) (ρ : X ≃ₗᵢ[ℝ] X) (A : ℕ → Y →L[ℝ] Y) (Γ : X →L[ℝ] Y) (Ev : Y →L[ℝ] X)
    (J Pu : X →L[ℝ] X) (K r₁ r₂ θ Cinv : ℝ),
    0 < k → 0 < θ → (∀ n, IsUnit (1 - A n)) → (∀ n, ‖Ring.inverse (1 - A n)‖ ≤ Cinv) →
    (∀ n, stepMap A Γ Ev (n + k) =
      (ρ.toContinuousLinearEquiv : X →L[ℝ] X) * stepMap A Γ Ev n *
        (ρ.symm.toContinuousLinearEquiv : X →L[ℝ] X)) →
    Pu * Pu = Pu →
    Pu * ((ρ.symm.toContinuousLinearEquiv : X →L[ℝ] X) * iterProd (stepMap A Γ Ev) k) =
      ((ρ.symm.toContinuousLinearEquiv : X →L[ℝ] X) * iterProd (stepMap A Γ Ev) k) * Pu →
    0 ≤ r₁ → r₁ < θ ^ k → θ ^ k < r₂ →
    (∀ n : ℕ, ‖((ρ.symm.toContinuousLinearEquiv : X →L[ℝ] X) * iterProd (stepMap A Γ Ev) k) ^ n *
      (1 - Pu)‖ ≤ K * r₁ ^ n) →
    (∀ (n : ℕ) (x : X), ‖Pu x‖ ≤ K * r₂⁻¹ ^ n *
      ‖(((ρ.symm.toContinuousLinearEquiv : X →L[ℝ] X) * iterProd (stepMap A Γ Ev) k) ^ n) (Pu x)‖) →
    (∀ y ∈ LinearMap.range (Pu : X →ₗ[ℝ] X), ∃ x ∈ LinearMap.range (Pu : X →ₗ[ℝ] X),
      ((ρ.symm.toContinuousLinearEquiv : X →L[ℝ] X) * iterProd (stepMap A Γ Ev) k) x = y) →
    Pu * J = Pu →
    ∃ R : lp (fun _ : ℕ => Y) ∞ →L[ℝ] X × lp (fun _ : ℕ => Y) ∞,
      (∀ g, (R g).1 ∈ LinearMap.range (Pu : X →ₗ[ℝ] X)) ∧
      ∀ g n, (R g).2 n - A n ((R g).2 n) -
        (if n = 0 then Γ (J (R g).1) else θ⁻¹ • Γ (Ev ((R g).2 (n - 1)))) = g n

/-- The proposition that the quadratic sequence problem has a solution for small data, given a
bounded right inverse of the linear one. Let `0 < θ ≤ 1` and let `g ↦ (e, z)` be a bounded right
inverse of the problem `zₙ - Aₙ zₙ - θ⁻¹ Γ (Ev zₙ₋₁) = gₙ`, with `Γ (J e)` as the last term for
`n = 0`. Then there are `ϱ₀ > 0` and `C₁` such that for `‖ξ‖ ≤ ϱ₀` the same equations with
`Γ (J e + ξ)` for `n = 0` and the right sides `θⁿ N(zₙ, zₙ)`, `N` bounded and bilinear, have a
solution `(e, z)` with `z` bounded and `‖e‖ ≤ C₁ ‖ξ‖`. -/
def ContractionStatement : Prop :=
  ∀ (X Y : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (A : ℕ → Y →L[ℝ] Y) (Γ : X →L[ℝ] Y) (Ev : Y →L[ℝ] X) (J : X →L[ℝ] X)
    (N : Y →L[ℝ] Y →L[ℝ] Y) (θ : ℝ) (R : lp (fun _ : ℕ => Y) ∞ →L[ℝ] X × lp (fun _ : ℕ => Y) ∞),
    0 < θ → θ ≤ 1 →
    (∀ g n, (R g).2 n - A n ((R g).2 n) -
      (if n = 0 then Γ (J (R g).1) else θ⁻¹ • Γ (Ev ((R g).2 (n - 1)))) = g n) →
    ∃ ϱ₀ > 0, ∃ C₁ : ℝ, ∀ ξ : X, ‖ξ‖ ≤ ϱ₀ → ∃ (e : X) (z : lp (fun _ : ℕ => Y) ∞),
      ‖e‖ ≤ C₁ * ‖ξ‖ ∧ ∀ n, z n - A n (z n) -
        (if n = 0 then Γ (J e + ξ) else θ⁻¹ • Γ (Ev (z (n - 1)))) = θ ^ n • N (z n) (z n)

/-- The proposition that a bounded projection `Pu` of finite rank on a Banach space has a bounded
`J` with `Pu * J = Pu` and values in a given dense subspace. -/
def SectionStatement : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (Pu : X →L[ℝ] X) (C' : Submodule ℝ X), Pu * Pu = Pu →
    FiniteDimensional ℝ (LinearMap.range (Pu : X →ₗ[ℝ] X)) → Dense (C' : Set X) →
    ∃ J : X →L[ℝ] X, Pu * J = Pu ∧ ∀ x, J x ∈ C'

end Breakdown
