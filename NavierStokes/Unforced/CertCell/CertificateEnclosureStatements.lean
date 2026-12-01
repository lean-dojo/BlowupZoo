/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.CertCell.CertificateStatements
public import NavierStokes.Unforced.CertCell.StatementDefs
public import NavierStokes.Unforced.CertCell.StatementDefsLemmas.Core
public import PDE.Analysis.Scalar.Inequalities

/-!
# The tree certificate with enclosures: node data known up to entrywise errors

The node conditions of a cell system ask that the data of a tree node agree with the true matrices
only up to two error matrices with nonnegative entries. We state the certificate in that form, and
`Breakdown.CertCell.Certificate.stateEnclosureCertificateNonneg_of_holds` shows that it still gives
nonnegativity: five propositions on signed trees imply `StateEnclosureCertificateNonneg`. The errors
are absorbed in the radii of the slack bound, as the remainder is.
`Breakdown.CertCell.stateEnclosureCertificateNonneg_holds` applies the theorem to the proofs of the
five.

## Motivation

The node conditions of a cell system do not ask that the data of a tree node are the true
matrices of the tree. They ask for agreement up to two error matrices with nonnegative
entries, one for the input of the node and one for its front. This is the form that fits
data known with error bounds. This module states the certificate in that form and proves
that it still shows nonnegativity. It serves the tree certificate of the cell layer (question
`unforced`).

## The idea

A real node has data `D` (input, base, pivot values, weights, radii, columns) and error
matrices `E`, `F` with nonnegative entries. The conditions say: `D.input(x)` is at most the
true input of the node plus `E(|x|)`; the front is at most the base, with the radii subtracted
outside the pivots, plus `F(|x|)`; and the weighted row sums of
`|slackRemainder| + E + F` are at most the radii. The errors are absorbed in the same way as
the remainder: `E(|x|) + F(|x|) ≤ Σᵢ ρᵢ xᵢ²` with `ρᵢ = wᵢ Σⱼ (E + F)ᵢⱼ/wⱼ`. So the slack bound
with the radii `r − ρ` gives the node inequality of a signed tree. A complex node is treated
in the same way through its coordinate realification. With the node inequalities the tree is
a signed tree, and the terminal statement applies.

## Main results

* **definition** `Breakdown.CertCell.Certificate.IsSignedStateEnclosureCertificate`: for a
  function `Q` on a set `V` and a signed state certificate `C`: `Q` is at most zero at the base
  point; the data of `C` are a state for the total form of the tree; the tree has one root;
  every node passes `PassesNodeEnclosure`; and the tree passes the pivot count.
* **definition** `Breakdown.CertCell.Certificate.StateEnclosureCertificateNonneg`: every `Q`
  with such a certificate satisfies `0 ≤ Q x` for all `x`.
* **definition** `Breakdown.CertCell.Certificate.RealNodeEnclosureBound`,
  `Breakdown.CertCell.Certificate.ComplexNodeEnclosureBound`: a node that passes the real,
  respectively the complex, enclosure conditions satisfies
  `front(ν)(x) + pivotGain(ν)(x) − columnLoss(ν)(x) ≤ input(ν)(x)`.
* **general lemma** `Breakdown.CertCell.Certificate.realNodeEnclosureBound_of_slackBound`:
  `SignedSlackBound` implies `RealNodeEnclosureBound`.
* **general lemma** `Breakdown.CertCell.Certificate.complexNodeEnclosureBound_of_parts`:
  `ComplexNodeRealBound`, `RealRestrictionValue` and `CoordinateSlack` imply
  `ComplexNodeEnclosureBound`.
* **general lemma** `Breakdown.CertCell.Certificate.isSignedTree_of_nodeEnclosures`: with the two
  node bounds, a tree with one root whose nodes pass `PassesNodeEnclosure` satisfies `IsSignedTree`.
* **general lemma** `Breakdown.CertCell.Certificate.stateEnclosureCertificateNonneg_of_parts`,
  `Breakdown.CertCell.Certificate.stateEnclosureCertificateNonneg_of_holds`:
  `StateEnclosureCertificateNonneg` from `SignedCertificateTerminal` and the two node bounds;
  and from `SignedCertificateTerminal`, `SignedSlackBound`, `ComplexNodeRealBound`,
  `RealRestrictionValue` and `CoordinateSlack`.

Four further theorems relate the node conditions without errors to the conditions with zero
errors; they are not listed. The module has 7 private lemmas.

## Relations

`Breakdown.CertCell.Certificate.PassesRealNodeEnclosure`,
`Breakdown.CertCell.Certificate.PassesComplexNodeEnclosure` and
`Breakdown.CertCell.Certificate.PassesNodeEnclosure` are defined in
`NavierStokes.Unforced.CertCell.StatementDefs`; the condition
`Breakdown.CertCell.TreeConditionsGiven` of a cell system asks for them at every node.
`Breakdown.CertCell.stateEnclosureCertificateNonneg_holds`
(`NavierStokes.Unforced.CertCell.CellLayerConclusion`) is `stateEnclosureCertificateNonneg_of_holds`
applied to the proofs of its five hypotheses, and `Breakdown.CertCell.treeReduction_of_tree`
(`NavierStokes.Unforced.CertCell.TopStatements`) applies it to the form value of a
perturbation.

## What stays open

The implications are proved for all trees. The five propositions are hypotheses of the last
theorem; the `Cert` modules prove them. That a given tree passes the enclosure conditions is a
condition on the data of a cell system, to be checked for a released certificate.
-/

open PDE.Analysis

@[expose] public section

open Matrix Breakdown.CellCert.Finite

noncomputable section

namespace Breakdown.CertCell.Certificate

def RealNodeEnclosureBound : Prop :=
  ∀ (A B : Type) [Fintype A] [Fintype B] (T : SignedTree A B) (ν : T.Node) (D : RealNodeData A B)
    (E F : Matrix (A ⊕ B) (A ⊕ B) ℝ), PassesRealNodeEnclosure T ν D E F → ∀ x : A ⊕ B → ℝ,
    quadValue (T.front ν) x + T.pivotGain ν x - T.columnLoss ν x ≤ quadValue (T.nodeInput ν) x

def ComplexNodeEnclosureBound : Prop :=
  ∀ (A B : Type) [Fintype A] [Fintype B] (T : SignedTree A B) (ν : T.Node) (D : ComplexNodeData A B)
    (E F : Matrix D.Index D.Index ℝ), PassesComplexNodeEnclosure T ν D E F → ∀ x : A ⊕ B → ℝ,
    quadValue (T.front ν) x + T.pivotGain ν x - T.columnLoss ν x ≤ quadValue (T.nodeInput ν) x

/-- The conditions for `C` to be a signed state certificate with enclosures for a function `Q` on a
set `V`. `Q` is at most zero at the base point, the data of `C` are a state for the total form of
the tree (`IsState`), and the tree has one root. Every node passes `PassesNodeEnclosure`, and the
tree passes the pivot count (`PassesPivotCount`). -/
structure IsSignedStateEnclosureCertificate {V : Type} (Q : V → ℝ) (C : SignedStateCertificate V) :
    Prop where
  base_value : Q C.basePoint ≤ 0
  state : (haveI := C.slavedFintype; haveI := C.freeFintype;
    IsState Q C.basePoint C.data C.freeMap C.tree.totalForm)
  root_parent : C.tree.parent C.tree.root = none
  only_root : ∀ ν, C.tree.parent ν = none → ν = C.tree.root
  node_conditions : ∀ ν, (haveI := C.slavedFintype; haveI := C.freeFintype; PassesNodeEnclosure C.tree ν)
  pivot_count : (haveI := C.slavedFintype; haveI := C.freeFintype; PassesPivotCount C.tree)

/-- The proposition that every `Q` with a certificate `C`, that is
`IsSignedStateEnclosureCertificate Q C`, satisfies `0 ≤ Q x` for all `x`. -/
def StateEnclosureCertificateNonneg : Prop :=
  ∀ (V : Type) (Q : V → ℝ) (C : SignedStateCertificate V), IsSignedStateEnclosureCertificate Q C →
    ∀ x, 0 ≤ Q x

/-- If `RealNodeEnclosureBound` and `ComplexNodeEnclosureBound` hold, a tree with one root whose
nodes pass `PassesNodeEnclosure` satisfies `IsSignedTree`. The two bounds say that a node that
passes the real, respectively the complex, enclosure conditions satisfies the node inequality:
`quadValue (T.front ν) x + T.pivotGain ν x` minus `T.columnLoss ν x` is at most
`quadValue (T.nodeInput ν) x`. -/
theorem isSignedTree_of_nodeEnclosures (h₁ : RealNodeEnclosureBound)
    (h₂ : ComplexNodeEnclosureBound) {A B : Type} [Fintype A] [Fintype B] (T : SignedTree A B)
    (hroot : T.parent T.root = none) (honly : ∀ ν, T.parent ν = none → ν = T.root)
    (hnode : ∀ ν, PassesNodeEnclosure T ν) : IsSignedTree T := by
  refine ⟨hroot, honly, fun ν x => ?_⟩
  rcases hnode ν with ⟨D, E, F, hD⟩ | ⟨D, E, F, hD⟩
  · exact h₁ A B T ν D E F hD x
  · exact h₂ A B T ν D E F hD x

theorem stateEnclosureCertificateNonneg_of_parts (h₁ : SignedCertificateTerminal)
    (h₂ : RealNodeEnclosureBound) (h₃ : ComplexNodeEnclosureBound) :
    StateEnclosureCertificateNonneg := by
  intro V Q C hC
  let := C.slavedFintype
  let := C.freeFintype
  exact h₁ V C.Slaved C.Free Q C.basePoint C.data C.freeMap C.tree
    (isSignedTree_of_nodeEnclosures h₂ h₃ C.tree hC.root_parent hC.only_root hC.node_conditions)
    hC.pivot_count hC.base_value hC.state

private theorem quadValue_le_weightedRows {n : Type*} [Fintype n] (E : Matrix n n ℝ)
    (w a : n → ℝ) (hw : ∀ j, 0 < w j) (hE : ∀ i j, 0 ≤ E i j) (hs : Eᵀ = E) :
    quadValue E a ≤ ∑ i, (w i * ∑ j, E i j / w j) * a i ^ 2 := by
  have hexp : quadValue E a = ∑ i, ∑ j, E i j * (a i * a j) := by
    simp only [quadValue, dotProduct, mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hsym : ∀ i j, E j i = E i j := fun i j => by
    have := congrFun (congrFun hs i) j
    simpa [transpose_apply] using this
  rw [hexp]
  calc ∑ i, ∑ j, E i j * (a i * a j)
      ≤ ∑ i, ∑ j, E i j * ((a i ^ 2 * w i / w j + a j ^ 2 * w j / w i) / 2) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (mul_le_half_sq_mul_div_add _ _ _ _ (hw i) (hw j)) (hE i j)
    _ = (∑ i, ∑ j, E i j * (a i ^ 2 * w i / w j)
          + ∑ i, ∑ j, E i j * (a j ^ 2 * w j / w i)) / 2 := by
        rw [← Finset.sum_add_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib, Finset.sum_div]
        exact Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ i, ∑ j, E i j * (a i ^ 2 * w i / w j) := by
        have : ∑ i, ∑ j, E i j * (a j ^ 2 * w j / w i)
            = ∑ i, ∑ j, E i j * (a i ^ 2 * w i / w j) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hsym]
        rw [this]
        ring
    _ = ∑ i, (w i * ∑ j, E i j / w j) * a i ^ 2 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => by ring


open Classical in
/-- `SignedSlackBound` implies `RealNodeEnclosureBound`. The conclusion says that a node of a signed
tree that passes `PassesRealNodeEnclosure` satisfies the node inequality: the front form plus the
pivot gain minus the column loss is at most the input form. `SignedSlackBound` bounds the form of a
symmetric real matrix from below when the weighted row sums of its slack remainder are at most the
radii. -/
theorem realNodeEnclosureBound_of_slackBound (h : SignedSlackBound) : RealNodeEnclosureBound := by
  intro A B _ _ T ν D E F hD x
  let := T.columnFintype
  let := D.posFintype
  set ρ : A ⊕ B → ℝ := fun i => D.weight i * ∑ j, (E + F) i j / D.weight j with hρ
  have hr : ∀ i, D.weight i * ∑ j, |slackRemainder D.input D.base (T.pivots ν) D.pivotValue
      D.posColumns (T.nodeColumns ν) i j| / D.weight j ≤ D.radius i - ρ i := by
    intro i
    have hb := hD.row_bound i
    have hsplit : D.weight i * ∑ j, (|slackRemainder D.input D.base (T.pivots ν) D.pivotValue
        D.posColumns (T.nodeColumns ν) i j| + E i j + F i j) / D.weight j
        = D.weight i * ∑ j, |slackRemainder D.input D.base (T.pivots ν) D.pivotValue
        D.posColumns (T.nodeColumns ν) i j| / D.weight j + ρ i := by
      simp only [hρ, ← mul_add, ← Finset.sum_add_distrib, Matrix.add_apply]
      congr 1
      exact Finset.sum_congr rfl fun j _ => by ring
    linarith
  have key := h (A ⊕ B) D.Pos T.Column D.input D.base (T.pivots ν) D.pivotValue D.weight
    (fun i => D.radius i - ρ i) D.posColumns (T.nodeColumns ν) hD.input_symm hD.base_symm
    hD.weight_pos hr x
  have e1 : ∀ g : A ⊕ B → ℝ,
      quadValue (D.base - pivotDiagonal (Finset.univ \ T.pivots ν) g) x
        = quadValue D.base x - ∑ j ∈ Finset.univ \ T.pivots ν, g j * x j ^ 2 := fun g => by
    rw [CellCert.Finite.quad_sub_forms, quadValue_pivotDiagonal]
  have hf := hD.front_upper x
  rw [e1] at key hf
  have hin := hD.input_lower x
  have hB : quadValue E (fun i => |x i|) + quadValue F (fun i => |x i|) ≤ ∑ i, ρ i * x i ^ 2 := by
    rw [← CellCert.Finite.quad_add]
    have hs : (E + F)ᵀ = E + F := by
      rw [transpose_add, hD.input_error_symm, hD.front_error_symm]
    have := quadValue_le_weightedRows (E + F) D.weight (fun i => |x i|) hD.weight_pos
      (fun i j => add_nonneg (hD.input_error_nonneg i j) (hD.front_error_nonneg i j)) hs
    simpa only [sq_abs] using this
  have hsd : ∑ j ∈ Finset.univ \ T.pivots ν, ρ j * x j ^ 2 + ∑ j ∈ T.pivots ν, ρ j * x j ^ 2
      = ∑ j, ρ j * x j ^ 2 := Finset.sum_sdiff (Finset.subset_univ _)
  have h1 : ∑ j ∈ Finset.univ \ T.pivots ν, (D.radius j - ρ j) * x j ^ 2
      = ∑ j ∈ Finset.univ \ T.pivots ν, D.radius j * x j ^ 2
        - ∑ j ∈ Finset.univ \ T.pivots ν, ρ j * x j ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h2 : ∑ j ∈ T.pivots ν, (D.pivotValue j - (D.radius j - ρ j)) * x j ^ 2
      = ∑ j ∈ T.pivots ν, (D.pivotValue j - D.radius j) * x j ^ 2
        + ∑ j ∈ T.pivots ν, ρ j * x j ^ 2 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h1, h2] at key
  have hgain : T.pivotGain ν x ≤ ∑ j ∈ T.pivots ν, (D.pivotValue j - D.radius j) * x j ^ 2 :=
    Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_right (hD.slack_le j hj) (sq_nonneg _)
  have hloss : ∑ c, (∑ i, T.nodeColumns ν i c * x i) ^ 2 = T.columnLoss ν x := by
    unfold SignedTree.columnLoss SignedTree.nodeColumns
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun c _ => ?_
    split_ifs with hc
    · simp only [dotProduct]
    · simp
  rw [hloss] at key
  linarith


open Classical in
/-- `ComplexNodeRealBound`, `RealRestrictionValue` and `CoordinateSlack` imply
`ComplexNodeEnclosureBound`. The conclusion says that a node of a signed tree that passes
`PassesComplexNodeEnclosure` satisfies the node inequality: the front form plus the pivot gain minus
the column loss is at most the input form. The hypotheses are the slack bound for the real
restriction of a Hermitian matrix, the value of a real restriction as a quadratic form, and the
slack of a coordinate realification. -/
theorem complexNodeEnclosureBound_of_parts (h₁ : ComplexNodeRealBound)
    (h₂ : RealRestrictionValue) (h₃ : CoordinateSlack) : ComplexNodeEnclosureBound := by
  intro A B _ _ T ν D E F hD x
  let := T.columnFintype
  let := D.indexFintype
  let := D.posFintype
  let := D.negFintype
  have hf := hD.front_upper x
  have hin := hD.input_lower x
  set z : D.Index → ℂ := D.coords.matrix *ᵥ ofRealVec x with hz
  set ρ : D.Index → ℝ := fun i => D.weight i * ∑ j, (E + F) i j / D.weight j with hρ
  have hr : ∀ i, D.weight i * ∑ j, ‖complexSlackRemainder D.input D.base D.pivot D.pivotValue
      D.posColumns D.negColumns i j‖ / D.weight j ≤ D.radius i - ρ i := by
    intro i
    have hb := hD.row_bound i
    have hsplit : D.weight i * ∑ j, (‖complexSlackRemainder D.input D.base D.pivot D.pivotValue
        D.posColumns D.negColumns i j‖ + E i j + F i j) / D.weight j
        = D.weight i * ∑ j, ‖complexSlackRemainder D.input D.base D.pivot D.pivotValue
        D.posColumns D.negColumns i j‖ / D.weight j + ρ i := by
      simp only [hρ, ← mul_add, ← Finset.sum_add_distrib, Matrix.add_apply]
      congr 1
      exact Finset.sum_congr rfl fun j _ => by ring
    linarith
  have key := h₁ D.Index (A ⊕ B) D.Pos D.Neg D.coords D.factor D.input D.base D.pivot D.pivotValue
    D.weight (fun i => D.radius i - ρ i) D.posColumns D.negColumns hD.coordinates
    hD.factor_nonneg hD.input_self_adjoint hD.base_self_adjoint hD.weight_pos hr x
  have hsmul : ∀ N : Matrix (A ⊕ B) (A ⊕ B) ℝ, quadValue (D.factor • N) x = D.factor * quadValue N x := by
    intro N
    simp only [quadValue, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  have e1 : ∀ g : D.Index → ℝ,
      quadValue (D.factor • realRestriction D.coords.matrix
        (D.base - complexDiagonal (Finset.univ \ D.pivot) g)) x
        = D.factor * Coupling.quadForm D.base z - D.factor * ∑ j ∈ Finset.univ \ D.pivot, g j * ‖z j‖ ^ 2 := by
    intro g
    rw [hsmul, h₂, formValue_sub, formValue_diagonal, mul_sub]
  have e2 : ∀ s : D.Index → ℝ,
      ∑ k ∈ D.coords.pivotImage D.pivot, D.factor * D.coords.slackOn D.pivot s k * x k ^ 2
        = D.factor * ∑ j ∈ D.pivot, s j * ‖z j‖ ^ 2 := by
    intro s
    rw [h₃ D.Index (A ⊕ B) D.coords D.pivot s x hD.coordinates, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [e1] at key hf
  rw [e2] at key
  have hB : D.factor * quadValue E (fun i => ‖z i‖) + D.factor * quadValue F (fun i => ‖z i‖)
      ≤ D.factor * ∑ i, ρ i * ‖z i‖ ^ 2 := by
    rw [← mul_add, ← CellCert.Finite.quad_add]
    have hs : (E + F)ᵀ = E + F := by
      rw [transpose_add, hD.input_error_symm, hD.front_error_symm]
    exact mul_le_mul_of_nonneg_left (quadValue_le_weightedRows (E + F) D.weight (fun i => ‖z i‖)
      hD.weight_pos (fun i j => add_nonneg (hD.input_error_nonneg i j) (hD.front_error_nonneg i j))
      hs) hD.factor_nonneg
  have hsd : D.factor * ∑ j ∈ Finset.univ \ D.pivot, ρ j * ‖z j‖ ^ 2 + D.factor * ∑ j ∈ D.pivot, ρ j * ‖z j‖ ^ 2
      = D.factor * ∑ j, ρ j * ‖z j‖ ^ 2 := by
    rw [← mul_add, Finset.sum_sdiff (Finset.subset_univ _)]
  have h1 : D.factor * ∑ j ∈ Finset.univ \ D.pivot, (D.radius j - ρ j) * ‖z j‖ ^ 2
      = D.factor * ∑ j ∈ Finset.univ \ D.pivot, D.radius j * ‖z j‖ ^ 2
        - D.factor * ∑ j ∈ Finset.univ \ D.pivot, ρ j * ‖z j‖ ^ 2 := by
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring
  have h2 : D.factor * ∑ j ∈ D.pivot, (D.pivotValue j - (D.radius j - ρ j)) * ‖z j‖ ^ 2
      = D.factor * ∑ j ∈ D.pivot, (D.pivotValue j - D.radius j) * ‖z j‖ ^ 2
        + D.factor * ∑ j ∈ D.pivot, ρ j * ‖z j‖ ^ 2 := by
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h1, h2] at key
  have hgain : T.pivotGain ν x ≤ ∑ k ∈ T.pivots ν,
      D.factor * D.coords.slackOn D.pivot (fun j => D.pivotValue j - D.radius j) k * x k ^ 2 :=
    Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_right (hD.slack_le k hk) (sq_nonneg _)
  rw [hD.pivots_eq, e2] at hgain
  obtain ⟨e, he, hec⟩ := hD.columns
  have hloss : ∑ c : D.Neg ⊕ D.Neg,
      (realColumns D.coords.matrix D.factor D.negColumns c ⬝ᵥ x) ^ 2 ≤ T.columnLoss ν x := by
    calc ∑ c : D.Neg ⊕ D.Neg, (realColumns D.coords.matrix D.factor D.negColumns c ⬝ᵥ x) ^ 2
        = ∑ c ∈ Finset.univ.map ⟨e, he⟩, (T.column c ⬝ᵥ x) ^ 2 := by
          rw [Finset.sum_map]
          exact Finset.sum_congr rfl fun c _ => by simp only [Function.Embedding.coeFn_mk, (hec c).2]
      _ ≤ T.columnLoss ν x := by
          unfold SignedTree.columnLoss
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => sq_nonneg _
          intro c hc
          obtain ⟨d, -, rfl⟩ := Finset.mem_map.1 hc
          simpa using (hec d).1
  linarith

theorem stateEnclosureCertificateNonneg_of_holds (h₁ : SignedCertificateTerminal)
    (h₂ : SignedSlackBound) (h₃ : ComplexNodeRealBound) (h₄ : RealRestrictionValue)
    (h₅ : CoordinateSlack) : StateEnclosureCertificateNonneg :=
  stateEnclosureCertificateNonneg_of_parts h₁ (realNodeEnclosureBound_of_slackBound h₂)
    (complexNodeEnclosureBound_of_parts h₃ h₄ h₅)

end Breakdown.CertCell.Certificate
