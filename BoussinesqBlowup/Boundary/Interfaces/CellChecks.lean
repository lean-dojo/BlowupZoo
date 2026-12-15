/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import BoussinesqBlowup.Boundary.Interfaces.BoxCertificates
public import Core.Numerics.MeshIndex
public import PDE.Numerics.Certificates.CellPairs.Pairs

/-!
# The cell checks of Appendix D.1 give the certificates on the box

## Motivation

Chen and Hou check the stability conditions of Part I on the bounded part of the quadrant cell
by cell: on each cell `Q_{kl} = [y_k, y_{k+1}] × [y_l, y_{l+1}]` of the mesh of Part II,
Appendix C.1 they bound the damping coefficients and the linear and nonlinear terms of Part I,
Section 5 by one number each, and check the final inequalities (D.4), (D.6), (D.10) with these
numbers; for the Hölder seminorms they bound the terms on pairs of cells and intervals of the
direction of `x - z`, Part I, Section 5.4.5, and check (D.16) there. The Lean hypothesis on the box,
`BoxCertificates`, is stated pointwise, with tables that are functions of the point. Does a check
of this cell form give the Lean hypothesis? (question `bb-assumed`)

## The idea

Tables indexed by cells (`CellTables`) become tables of points (`CellTables.toTables`) by
evaluating them at the cell of the point, `Core.meshIndex`, the largest `k < n` with `y_k ≤ t`.
For a mesh with `y₀ = 0` and `n > 0` cells, every point of the box region `(0, yₙ]²` lies in the
cell of its indices, and both indices are below `n` (`mem_box_meshIndex`); every pair of
`BoxCertificates` is a pair of the cells of its two points (`isCellPair_meshIndex`). So each field
of `BoxCertificates` at a point is the field of `CellChecks` at the cell of the point, or at the
pair of cells of the pair.

## Main results

* `CellTables`: the tables of the cells and of the pairs of cells (definition).
* `CellTables.toTables`: the tables of points read at the selected cells (definition).
* `IsCellPair`: the pairs of `BoxCertificates` that a pair of cells holds (definition).
* `CellChecks`: the cell checks of Part I, Appendix D.1 (definition).
* `mem_box_meshIndex`, `isCellPair_meshIndex`: a point of the box lies in the cell of its
  indices, and a pair of the box is a pair of its cells.
* `CellChecks.boxCertificates`: the cell checks give `BoxCertificates` for the tables
  `CellTables.toTables` on the box region `(0, yₙ]²`.

## Relations

`BoxCertificates` and `IsBoxPair` are in `Interfaces/BoxCertificates.lean`; there
`BoxCertificates` is the field `NumericalBounds.box` of `Interfaces/Bundle.lean`, with
`Y = boxEdge`. The cells and boxes are PDEAtlas's `CAS.Numerics.CellPairs.cell` and
`CAS.Numerics.CellPairs.box`, and `Core.meshIndex` is in `Core/Numerics/MeshIndex.lean`. No main
theorem uses this module: the main theorems take `NumericalBounds` as a hypothesis, and this
module shows that the hypothesis on the box follows from checks of a sufficient cell form.

## What stays open

`CellChecks` is a hypothesis: the bounds on each cell and the numbers of the cells would come from
a computation like the authors', who print no numbers; for (D.16) their numbers have another
form. The mesh of the papers is `0 = y₀ < y₁ < … < y_{N-1} = L`, `N = 748`, `L` of order `10¹⁵`,
Part II, Appendix C.1; here `n = N - 1` cells and `y n = L`. The pairs of cells are quantified
over all the pairs of the box at distance below `ρ` that they hold; the paper's reduction of these
pairs to finitely many cell pairs (cases (a.1)-(a.3)) is not formalized here. The form is
sufficient, not the paper's, for (D.16): Part I, Section 5.4.5 also partitions the ratio of the
components of `x - z` into intervals and bounds the combined margin (5.56) on each, with the base
point chosen by the sizes of `m₁`, `m₂` of (5.47), while `CellChecks` asks for one base point per
pair of cells and separate numbers for the damping, linear and nonlinear parts on the whole pair;
the paper does not show that its numbers meet this. The two-point damping and linear fields bound
the terms at the points of the pair, not by a finite check, and the nonlinear number of a pair
enters (D.16) and the sums. The bundle includes the assembled nonlinear charge in the box
entry before applying this comparison. The signed margin remains a separate test.

## Reference

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, Appendix D.1 and Supplementary material I, Section 8.
* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data II: Rigorous numerics*, Appendix C.1.
-/

@[expose] public noncomputable section

namespace Boussinesq.BoundaryBlowup

open CAS.Numerics.CellPairs

set_option linter.missingDocs true

/-- **The tables of the mesh cells**, Part I, Appendix D.1: the values of the stability tables on
the cells `Q_{kl} = [y_k, y_{k+1}] × [y_l, y_{l+1}]` of the box (for the one-point tables) and on
the pairs of cells `(Q_{ab}, Q_{cd})` (for the two-point tables), with one number for the
off-diagonal sums. The paper computes numbers of this kind cell by cell, for (D.16) in another
form (Part I, Section 5.4.5), and prints none of them. -/
structure CellTables where
  /-- Upper bounds of `d^num_{i,L}(φᵢ)` on a cell; they enter (D.4). -/
  dampDecay : Fin 3 → ℕ → ℕ → ℝ
  /-- The linear tables `Lᵢ(φᵢ)` of (D.2) on a cell. -/
  linearDecay : Fin 3 → ℕ → ℕ → ℝ
  /-- The nonlinear tables `NFᵢ(φᵢ)` of (D.3) on a cell. -/
  nonlinearDecay : Fin 3 → ℕ → ℕ → ℝ
  /-- Upper bound of `d^num_{1,L}(φ₄)` on a cell; it enters (D.6). -/
  dampAxis : ℕ → ℕ → ℝ
  /-- The linear table `L₁(φ₄)` of (D.5) on a cell. -/
  linearAxis : ℕ → ℕ → ℝ
  /-- The nonlinear table `NF₁(φ₄)` of (D.5) on a cell, unscaled. -/
  nonlinearAxis : ℕ → ℕ → ℝ
  /-- Upper bounds of `d^num_{i,L}(φ_{g,i})` on a cell; they enter (D.10). -/
  dampGrow : Fin 3 → ℕ → ℕ → ℝ
  /-- The linear tables `Lᵢ(φ_{g,i})` of (D.7) on a cell. -/
  linearGrow : Fin 3 → ℕ → ℕ → ℝ
  /-- The nonlinear tables `NFᵢ(φ_{g,i})` of (D.9) on a cell. -/
  nonlinearGrow : Fin 3 → ℕ → ℕ → ℝ
  /-- The base point of the two-point damping coefficient on a pair of cells: the point of the
  first cell if `true`, of the second if `false` (Part I (D.16)). -/
  basePoint : Fin 3 → ℕ → ℕ → ℕ → ℕ → Bool
  /-- Upper bounds of the two-point damping coefficient on a pair of cells; they enter (D.16). -/
  dampHolder : Fin 3 → ℕ → ℕ → ℕ → ℕ → ℝ
  /-- The linear two-point tables of (D.12), (D.13) and the linear line of (D.15) on a pair of
  cells. -/
  linearHolder : Fin 3 → ℕ → ℕ → ℕ → ℕ → ℝ
  /-- The nonlinear two-point tables of (D.14) and the nonlinear line of (D.15) on a pair of
  cells. -/
  nonlinearHolder : Fin 3 → ℕ → ℕ → ℕ → ℕ → ℝ
  /-- A common bound `M` of the off-diagonal sums, Part I Lemma A.2 (A.11). -/
  offDiagonalBound : ℝ

/-- The tables of the box read at the cells of the mesh `y₀, …, yₙ` that `Core.meshIndex` selects:
at a point `x` the value of the cell `(meshIndex y n x₀, meshIndex y n x₁)`, at a pair the value
of the pair of these cells. They are constant where the selected indices are fixed; a knot inside
an increasing mesh gets the cell to its right. -/
def CellTables.toTables (T : CellTables) (y : ℕ → ℝ) (n : ℕ) : StabilityTables where
  dampDecay i x := T.dampDecay i (Core.meshIndex y n (x 0)) (Core.meshIndex y n (x 1))
  linearDecay i x := T.linearDecay i (Core.meshIndex y n (x 0)) (Core.meshIndex y n (x 1))
  nonlinearDecay i x := T.nonlinearDecay i (Core.meshIndex y n (x 0)) (Core.meshIndex y n (x 1))
  dampAxis x := T.dampAxis (Core.meshIndex y n (x 0)) (Core.meshIndex y n (x 1))
  linearAxis x := T.linearAxis (Core.meshIndex y n (x 0)) (Core.meshIndex y n (x 1))
  nonlinearAxis x := T.nonlinearAxis (Core.meshIndex y n (x 0)) (Core.meshIndex y n (x 1))
  dampGrow i x := T.dampGrow i (Core.meshIndex y n (x 0)) (Core.meshIndex y n (x 1))
  linearGrow i x := T.linearGrow i (Core.meshIndex y n (x 0)) (Core.meshIndex y n (x 1))
  nonlinearGrow i x := T.nonlinearGrow i (Core.meshIndex y n (x 0)) (Core.meshIndex y n (x 1))
  basePoint i x z := T.basePoint i (Core.meshIndex y n (x 0)) (Core.meshIndex y n (x 1))
    (Core.meshIndex y n (z 0)) (Core.meshIndex y n (z 1))
  dampHolder i x z := T.dampHolder i (Core.meshIndex y n (x 0)) (Core.meshIndex y n (x 1))
    (Core.meshIndex y n (z 0)) (Core.meshIndex y n (z 1))
  linearHolder i x z := T.linearHolder i (Core.meshIndex y n (x 0)) (Core.meshIndex y n (x 1))
    (Core.meshIndex y n (z 0)) (Core.meshIndex y n (z 1))
  nonlinearHolder i x z := T.nonlinearHolder i (Core.meshIndex y n (x 0))
    (Core.meshIndex y n (x 1)) (Core.meshIndex y n (z 0)) (Core.meshIndex y n (z 1))
  offDiagonalBound := T.offDiagonalBound

/-- The pairs of points that a pair of cells `(Q_{ab}, Q_{cd})` of the box, `a, b, c, d < n`,
holds and that `BoxCertificates` asks about: `x ∈ Q_{ab}`, `z ∈ Q_{cd}`, both in the box region
`(0, yₙ]²`, distinct, `x₁ ≤ z₁` and at distance below `ρ`. -/
def IsCellPair (y : ℕ → ℝ) (n : ℕ) (ρ : ℝ) (a b c d : ℕ) (x z : ℝ^2) : Prop :=
  a < n ∧ b < n ∧ c < n ∧ d < n ∧ IsBoxPair (y n) ρ x z ∧ x 0 ≤ z 0 ∧ x ≠ z ∧
    x ∈ box y y n n a b ∧ z ∈ box y y n n c d

/-- **The cell checks of Part I, Appendix D.1** on the mesh `0 = y₀, y₁, …, yₙ = Y` with the tables
`T` of the cells: on every cell `Q_{kl}`, `k, l < n`, the damping and both forcing terms satisfy
the joint point test, (D.4), (D.6) or (D.10); on every pair of
cells that holds an ordered pair (`IsCellPair`), its physical damping, linear envelope and
retained nonlinear entry share one margin. This still requires comparing the signed numerical
row on its direction bin with the envelope at that same base and separation. The
mesh of the papers is `0 = y₀ < y₁ < … < y_{N-1} = L`, `N = 748`, Part II, Appendix C.1: in Lean
`n = N - 1` cells and `y n = L`. -/
structure CellChecks (P : FrozenProfile) (br : ResidualBudget) (bf : ForcingBudget)
    (A : VelocityApproximation) (v : VelocityBudget A) (rate : ℝ) (y : ℕ → ℝ) (n : ℕ)
    (T : CellTables) (ρ : ℝ) : Prop where
  /-- The decay signed physical margin at the observation, not three separate maxima. -/
  decay : ∀ i, ∀ k < n, ∀ l < n, ∀ x ∈ boxRegion (y n), x ∈ box y y n n k l →
    (SupWeight.decay i).margin P br bf rate x
  /-- The axis signed physical margin at the observation, not three separate maxima. -/
  axis : ∀ k < n, ∀ l < n, ∀ x ∈ boxRegion (y n), x ∈ box y y n n k l →
    SupWeight.axis.margin P br bf rate x
  /-- The grow signed physical margin at the observation, not three separate maxima. -/
  grow : ∀ i, ∀ k < n, ∀ l < n, ∀ x ∈ boxRegion (y n), x ∈ box y y n n k l →
    (SupWeight.grow i).margin P br bf rate x
  /-- The selected base, linear envelope and retained nonlinear entry share the margin
  on every ordered pair in the cell. The source's signed price still requires comparison. -/
  holder : ∀ i a b c d x z, IsCellPair y n ρ a b c d x z →
    let base := T.basePoint i a b c d
    P.linearHolderBound A v i base x z energyThreshold + T.nonlinearHolder i a b c d +
      P.holderDampingCoefficient i (if base then x else z) x z * energyThreshold ≤
        -rate * energyThreshold

variable {y : ℕ → ℝ} {n : ℕ}

/-- A point of the box region `(0, yₙ]²` of a mesh with `y₀ = 0` and `n > 0` lies in its assigned
cell, one of the `n²` cells of the box. -/
theorem mem_box_meshIndex (hy : y 0 = 0) (hn : 0 < n) {x : ℝ^2} (hx : x ∈ boxRegion (y n)) :
    Core.meshIndex y n (x 0) < n ∧ Core.meshIndex y n (x 1) < n ∧
      x ∈ box y y n n (Core.meshIndex y n (x 0)) (Core.meshIndex y n (x 1)) :=
  ⟨Core.meshIndex_lt hn, Core.meshIndex_lt hn,
    Core.mem_cell_meshIndex hn (hy ▸ hx.1.1.le) hx.2.1,
    Core.mem_cell_meshIndex hn (hy ▸ hx.1.2.le) hx.2.2⟩

/-- A pair of `BoxCertificates` is a pair of its assigned cells. -/
theorem isCellPair_meshIndex (hy : y 0 = 0) (hn : 0 < n) {ρ : ℝ} {x z : ℝ^2}
    (hxz : IsBoxPair (y n) ρ x z) (h0 : x 0 ≤ z 0) (hne : x ≠ z) :
    IsCellPair y n ρ (Core.meshIndex y n (x 0)) (Core.meshIndex y n (x 1))
      (Core.meshIndex y n (z 0)) (Core.meshIndex y n (z 1)) x z :=
  ⟨Core.meshIndex_lt hn, Core.meshIndex_lt hn, Core.meshIndex_lt hn, Core.meshIndex_lt hn, hxz, h0,
    hne, (mem_box_meshIndex hy hn hxz.1).2.2, (mem_box_meshIndex hy hn hxz.2.1).2.2⟩

/-- **The cell checks give the certificates on the box**: if the mesh starts at `y₀ = 0`, has
`n > 0` cells, and the cell checks hold for the tables `T` of the cells, then the tables read at
the selected cells (`CellTables.toTables`) satisfy `BoxCertificates` on the box region
`boxRegion (y n) = (0, yₙ]²` with the edge `yₙ` and the same `ρ`. -/
theorem CellChecks.boxCertificates {P : FrozenProfile} {br : ResidualBudget}
    {bf : ForcingBudget} {A : VelocityApproximation} {v : VelocityBudget A} {rate : ℝ}
    {T : CellTables} {ρ : ℝ} (hy : y 0 = 0) (hn : 0 < n)
    (h : CellChecks P br bf A v rate y n T ρ) :
    BoxCertificates P br bf A v rate (T.toTables y n) (y n) ρ where
  decay i x hx := by
    obtain ⟨hk, hl, hm⟩ := mem_box_meshIndex hy hn hx
    exact h.decay i _ hk _ hl x hx hm
  axis x hx := by
    obtain ⟨hk, hl, hm⟩ := mem_box_meshIndex hy hn hx
    exact h.axis _ hk _ hl x hx hm
  grow i x hx := by
    obtain ⟨hk, hl, hm⟩ := mem_box_meshIndex hy hn hx
    exact h.grow i _ hk _ hl x hx hm
  holder i x z hxz h0 hne := by
    have paid := h.holder i _ _ _ _ x z (isCellPair_meshIndex hy hn hxz h0 hne)
    cases base : T.basePoint i (Core.meshIndex y n (x 0)) (Core.meshIndex y n (x 1))
      (Core.meshIndex y n (z 0)) (Core.meshIndex y n (z 1)) <;>
      simpa [PDE.Analysis.WeightedAllowance.Paid, StabilityTables.pairObservation,
        CellTables.toTables, base] using paid

end Boussinesq.BoundaryBlowup
