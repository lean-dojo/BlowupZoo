/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import BoussinesqBlowup.Boundary.Interfaces.PoissonErrorCertificates
public import PDE.Numerics.Certificates.CellPairs.Pairs

/-!
# The cell bounds of the Poisson error give its localized sup norms

## Motivation

The localized velocity estimates of Part II, Section 4.7 bound the Poisson-error remainder `ε̄₁`
on the regions `D_j(x)`, `D_j(x, z)` of the velocity budget instead of the whole quadrant. Chen and
Hou bound `‖ε̄₁ φ_elli‖_{L^∞(D)}` "by using the piecewise estimates of `ε̄` … and covering the
region": one bound per cell of the mesh, and on a region the largest bound of the cells that meet
it. Can the same cell bounds give both the optional one-point price and the pair-indexed
price on the regions of `PoissonLocalPairCertificate`? (question `bb-assumed`)

## The idea

The cells `box y y n n k l`, `k, l ≤ n`, of a mesh `y₀, …, yₙ` cover `[y₀, ∞)²`, the last cells
being unbounded (`subset_iUnion_box`). The sup on a set covered by sets is at most any common
bound of the sups on those that meet it (`supNormOn_le_of_cover`). So the numbers of the cells
bound the sup on a region of `[y₀, ∞)²` by the maximum of `0` and the numbers of the cells that
meet the region (`cellMax`).

## Main results

* `supNormOn_le_of_cover`: the sup on a covered set is at most a bound of the sups on the covering
  sets that meet it.
* `subset_iUnion_box`: the cells of the mesh cover `[y₀, ∞)²`.
* `cellMax`: the maximum of `0` and the numbers of the cells that meet a set (definition).
* `supNormOn_le_cellMax`: cell bounds give the bound on a region by `cellMax`.
* `poissonRegions_of_cells`: cell bounds of `ε̄₁ φ_elli` on a mesh with `y₀ = 0` give the fields
  optional one-point and pair-indexed supremum bounds for the tables of `cellMax`, if the
  regions of the velocity budget lie in `[0, ∞)²`.

## Relations

`PoissonErrorCertificates` is in `Interfaces/PoissonErrorCertificates.lean`, a field of
`NumericalBounds` of `Interfaces/Bundle.lean`; `supNormOn` is in `Interfaces/Norms.lean`. The cells
are PDEAtlas's `CAS.Numerics.CellPairs.cell` and `CAS.Numerics.CellPairs.box`, as in
`Interfaces/CellChecks.lean`. No main theorem uses this module: the main theorems take
`NumericalBounds` as a hypothesis, and the cell form supplies both regional prices.

## What stays open

The bounds on the cells are hypotheses, one for every cell of the mesh, the unbounded cells of
index `n` included. Part II obtains piecewise bounds of the error from piecewise derivative bounds
(Section 3.6 and Supplementary material II, Section 8), and Figure 4 illustrates them, but no table
of bounds on these cells is printed, and Section 4.7 does not track a bound on each small cell.
Part II brings the part of a region outside the quadrant back into it by the symmetry of the error
(Section 4.7, the regions `±R(x̂, k)`); here the regions are assumed to lie in `[0, ∞)²`, and that
step is not formalized. The global and local Hölder seminorms need two-point
bounds of the error (Part II, Appendix E.1), and the fields `functional` and `mixed` do not follow
from these sup bounds (Part II, Appendix C.4 bounds the functionals by piecewise derivative bounds
and quadrature); they stay as they are.

## Reference

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data II: Rigorous numerics*, Sections 3.6 and 4.7, Appendix C.1.
-/

@[expose] public noncomputable section

namespace Boussinesq.BoundaryBlowup

open CAS.Numerics.CellPairs

set_option linter.missingDocs true

/-- If `D` is covered by the sets `B i`, `i ∈ s`, and the sup of `|f|` on every `B i` that meets
`D` is at most `M`, then so is the sup of `|f|` on `D`. -/
theorem supNormOn_le_of_cover {ι : Type*} {D : Set (ℝ^2)} {f : ℝ^2 → ℝ} {s : Set ι}
    {B : ι → Set (ℝ^2)} {M : ENNReal} (hD : D ⊆ ⋃ i ∈ s, B i)
    (hM : ∀ i ∈ s, (B i ∩ D).Nonempty → supNormOn (B i) f ≤ M) : supNormOn D f ≤ M := by
  refine iSup₂_le fun x hx ↦ ?_
  obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.1 (hD hx)
  exact (le_iSup₂ (f := fun y (_ : y ∈ B i) ↦ ‖f y‖ₑ) x hxi).trans (hM i hi ⟨x, hxi, hx⟩)

/-- The cells `box y y n n k l`, `k, l ≤ n`, of the mesh `y₀, …, yₙ` cover `[y₀, ∞)²`. -/
theorem subset_iUnion_box {y : ℕ → ℝ} {n : ℕ} {D : Set (ℝ^2)}
    (hD : D ⊆ {x | y 0 ≤ x 0 ∧ y 0 ≤ x 1}) :
    D ⊆ ⋃ p ∈ {p : ℕ × ℕ | p.1 ≤ n ∧ p.2 ≤ n}, box y y n n p.1 p.2 := by
  intro x hx
  obtain ⟨k, hk, hxk⟩ := exists_mem_cell (n := n) (hD hx).1
  obtain ⟨l, hl, hxl⟩ := exists_mem_cell (n := n) (hD hx).2
  exact Set.mem_iUnion₂.2 ⟨(k, l), ⟨hk, hl⟩, hxk, hxl⟩

open Classical in
/-- The maximum of `0` and the numbers `N k l` of the cells `box y y n n k l`, `k, l ≤ n`, that
meet `D`. -/
def cellMax (y : ℕ → ℝ) (n : ℕ) (N : ℕ → ℕ → ℝ) (D : Set (ℝ^2)) : ℝ :=
  (((Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter
    fun p ↦ (box y y n n p.1 p.2 ∩ D).Nonempty).sup fun p ↦ (N p.1 p.2).toNNReal : NNReal)

/-- If the numbers `N k l` bound the sup of `|f|` on the cells of the mesh `y₀, …, yₙ`, then the
sup on a set `D ⊆ [y₀, ∞)²` is at most the maximum of `0` and the numbers of the cells that meet
`D`. -/
theorem supNormOn_le_cellMax {y : ℕ → ℝ} {n : ℕ} {N : ℕ → ℕ → ℝ} {f : ℝ^2 → ℝ}
    {D : Set (ℝ^2)} (hD : D ⊆ {x | y 0 ≤ x 0 ∧ y 0 ≤ x 1})
    (hN : ∀ k ≤ n, ∀ l ≤ n, supNormOn (box y y n n k l) f ≤ ENNReal.ofReal (N k l)) :
    supNormOn D f ≤ ENNReal.ofReal (cellMax y n N D) := by
  classical
  refine supNormOn_le_of_cover (subset_iUnion_box hD) fun p hp hne ↦
    (hN p.1 hp.1 p.2 hp.2).trans (ENNReal.ofReal_le_ofReal ?_)
  have hmem : p ∈ (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter
      fun p ↦ (box y y n n p.1 p.2 ∩ D).Nonempty :=
    Finset.mem_filter.2 ⟨Finset.mem_product.2
      ⟨Finset.mem_range.2 (Nat.lt_succ_of_le hp.1), Finset.mem_range.2 (Nat.lt_succ_of_le hp.2)⟩,
      hne⟩
  refine (Real.le_coe_toNNReal _).trans ?_
  unfold cellMax
  exact_mod_cast Finset.le_sup (f := fun p ↦ (N p.1 p.2).toNNReal) hmem

/-- **The cell bounds give the localized sup norms of the Poisson error**, Part II, Section 4.7:
if the numbers `N k l` bound the sup of `|ε̄₁ φ_elli|` on the cells `box y y n n k l`, `k, l ≤ n`,
of a mesh with `y₀ = 0`, and the regions `D_j(x)`, `D_j(x, z)` of the velocity budget `b` lie in
`[0, ∞)²`, then the tables `cellMax y n N (D_j(x))` and `cellMax y n N (D_j(x, z))` satisfy the
one-point and pair-indexed regional prices. -/
theorem poissonRegions_of_cells {P : FrozenProfile} {A : VelocityApproximation}
    {b : VelocityBudget A} {y : ℕ → ℝ} {n : ℕ} {N : ℕ → ℕ → ℝ} (hy : y 0 = 0)
    (hN : ∀ k ≤ n, ∀ l ≤ n, supNormOn (box y y n n k l)
      (fun p ↦ P.poissonErrorRemainder p * ellipticWeight p) ≤ ENNReal.ofReal (N k l))
    (hD : ∀ j, ∀ x ∈ quadrant, b.region j x ⊆ {p | 0 ≤ p 0 ∧ 0 ≤ p 1})
    (hD' : ∀ j, ∀ x ∈ quadrant, ∀ z ∈ quadrant, b.holderRegion j x z ⊆ {p | 0 ≤ p 0 ∧ 0 ≤ p 1}) :
    (∀ j, ∀ x ∈ quadrant,
      supNormOn (b.region j x) (fun p ↦ P.poissonErrorRemainder p * ellipticWeight p) ≤
        ENNReal.ofReal (cellMax y n N (b.region j x))) ∧
    ∀ j, ∀ x ∈ quadrant, ∀ z ∈ quadrant,
      supNormOn (b.holderRegion j x z) (fun p ↦ P.poissonErrorRemainder p * ellipticWeight p) ≤
        ENNReal.ofReal (cellMax y n N (b.holderRegion j x z)) := by
  refine ⟨fun j x hx ↦ supNormOn_le_cellMax ?_ hN, fun j x hx z hz ↦ supNormOn_le_cellMax ?_ hN⟩
  · intro p hp
    rw [hy]
    exact hD j x hx hp
  · intro p hp
    rw [hy]
    exact hD' j x hx z hz hp

end Boussinesq.BoundaryBlowup
