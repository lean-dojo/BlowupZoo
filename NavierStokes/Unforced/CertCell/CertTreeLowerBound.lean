/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.CertificateStatements

/-!
# The root form of a signed tree lies below the sum of the leaf forms

In the tree certificate each node passes a front matrix to its parent, and if every node loses
nothing in this step, the root form bounds the sum of the leaf forms from below. The main result is
`Breakdown.CertCell.Certificate.signedTreeLowerBound`: for every signed tree `T` on finite sets with
`IsSignedTree T` and every real vector `x`, `quadValue T.rootForm x ≤ quadValue T.totalForm x`.
`Breakdown.CertCell.Certificate.signedCertificateTerminal` uses it.

## Motivation

In the tree certificate the quadratic form to be bounded is the sum of the forms at the
leaves. Each node passes a front matrix to its parent. If every node loses nothing in this
step, what does the root say about the whole sum? This module proves the telescoping bound.
It is a lemma of linear algebra for the cell layer (question `unforced`).

## The idea

The input of a node is the sum of the forms of its leaves and of the fronts of its children.
A signed tree satisfies at each node `ν`:
`front(ν)(x) + pivotGain(ν)(x) − columnLoss(ν)(x) ≤ input(ν)(x)`. Sum over all nodes. Every leaf
form occurs once on the right. Every front except the one of the root occurs once on the
right and once on the left, because every node other than the root has exactly one parent.
What remains is `front(root) + Σ_ν pivotGain(ν) − Σ_ν columnLoss(ν) ≤ Σ_leaves leafForm`, and the
left side is the root form.

## Main results

* **general lemma** `Breakdown.CertCell.Certificate.signedTreeLowerBound`: the proposition
  `SignedTreeLowerBound`: for every signed tree `T` on finite sets with `IsSignedTree T` and
  every real vector `x`, `quadValue T.rootForm x ≤ quadValue T.totalForm x`.

The module has 5 private lemmas on the quadratic value of sums, diagonal matrices and outer
products.

## Relations

`Breakdown.CertCell.Certificate.IsSignedTree` and the forms are defined in
`NavierStokes.Unforced.CertCell.CertificateStatements`, and
`Breakdown.CertCell.Certificate.SignedTree` in `NavierStokes.Unforced.CertCell.StatementDefs`.
`Breakdown.CertCell.Certificate.signedCertificateTerminal`
(`NavierStokes.Unforced.CertCell.Certificate`) uses the result.

## What stays open

Nothing: the bound is proved for every signed tree. That each node satisfies its inequality
is the content of the slack bounds and of the node conditions of a cell system.
-/

@[expose] public section

open Matrix Breakdown.CellCert.Finite

noncomputable section

namespace Breakdown.CertCell.Certificate

/-- The root form of a signed tree lies below the sum of its leaf forms. For every signed tree `T`
on finite sets with `IsSignedTree T` and every real vector `x`,
`quadValue T.rootForm x ≤ quadValue T.totalForm x`. The proof sums the node inequality
`front(ν) + pivotGain(ν) - columnLoss(ν) ≤ input(ν)` over all nodes: every leaf form occurs once on
the right, and every front except that of the root cancels, because every node other than the root
has exactly one parent. -/
theorem signedTreeLowerBound : SignedTreeLowerBound := by
  intro A B _ _ T hT x
  classical
  let _ := T.leafFintype
  let _ := T.nodeFintype
  let _ := T.columnFintype
  set f : T.Node → ℝ := fun μ => quadValue (T.front μ) x with hf
  set g : T.Leaf → ℝ := fun l => quadValue (T.leafForm l) x with hg
  have hsum : ∑ ν, (f ν + T.pivotGain ν x - T.columnLoss ν x) ≤ ∑ ν, quadValue (T.nodeInput ν) x :=
    Finset.sum_le_sum (fun ν _ => hT.node_bound ν x)
  have hin : ∀ ν, quadValue (T.nodeInput ν) x =
      (∑ l, if T.leafNode l = ν then g l else 0) + ∑ μ, if T.parent μ = some ν then f μ else 0 := by
    intro ν
    unfold SignedTree.nodeInput
    rw [CellCert.Finite.quad_add, CellCert.Finite.quad_sum, CellCert.Finite.quad_sum, Finset.sum_filter, Finset.sum_filter]
  have hleaves : ∑ ν, (∑ l, if T.leafNode l = ν then g l else 0) = ∑ l, g l := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    simp
  have hkids : ∑ ν, (∑ μ, if T.parent μ = some ν then f μ else 0) = ∑ μ, f μ - f T.root := by
    rw [Finset.sum_comm]
    have h1 : ∀ μ ∈ (Finset.univ : Finset T.Node),
        (∑ ν, if T.parent μ = some ν then f μ else 0) = f μ - if μ = T.root then f μ else 0 := by
      intro μ _
      by_cases hne : μ = T.root
      · subst hne
        simp [hT.root_parent]
      · obtain ⟨ν0, hν0⟩ : ∃ ν0, T.parent μ = some ν0 := by
          cases h : T.parent μ with
          | none => exact absurd (hT.only_root μ h) hne
          | some ν0 => exact ⟨ν0, rfl⟩
        rw [hν0]
        simp [hne]
    rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib]
    simp
  have htot : quadValue T.totalForm x = ∑ l, g l := by
    unfold SignedTree.totalForm
    rw [CellCert.Finite.quad_sum]
  have hgain : ∀ ν, quadValue (diagonal (fun j => if j ∈ T.pivots ν then T.slack ν j else 0)) x
      = T.pivotGain ν x := by
    intro ν
    rw [CellCert.Finite.quad_diagonal_form]
    unfold SignedTree.pivotGain
    simp only [ite_mul, zero_mul]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  have hloss : ∑ c, quadValue (vecMulVec (T.column c) (T.column c)) x = ∑ ν, T.columnLoss ν x := by
    unfold SignedTree.columnLoss
    simp only [CellCert.Finite.quad_outer_form]
    rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun c => {T.columnNode c})]
    · simp
    · intro c ν
      simp [eq_comm]
  have hroot : quadValue T.rootForm x = f T.root + ∑ ν, T.pivotGain ν x - ∑ ν, T.columnLoss ν x := by
    unfold SignedTree.rootForm
    rw [CellCert.Finite.quad_sub_forms, CellCert.Finite.quad_add, CellCert.Finite.quad_sum, CellCert.Finite.quad_sum, ← hloss]
    simp only [hgain, hf]
  rw [Finset.sum_congr rfl (fun ν _ => hin ν), Finset.sum_add_distrib, hleaves, hkids,
    Finset.sum_sub_distrib, Finset.sum_add_distrib] at hsum
  rw [hroot, htot]
  linarith
