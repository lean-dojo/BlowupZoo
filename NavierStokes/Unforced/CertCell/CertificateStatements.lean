/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.FracCell.FiniteDefs
public import NavierStokes.Unforced.CertCell.StatementDefs

/-!
# Statements of the tree certificate for a function bounded below by a quadratic form

The tree certificate shows that a function `Q` is nonnegative when it is bounded below by a
quadratic form of finitely many variables, the sum of the leaf forms of a tree. We state the lemmas
of the argument, starting with the state condition `Breakdown.CertCell.Certificate.IsState`:
`z₀ v₀ = 0` and `quadValue Ψ (z₀ x + L u, u) ≤ Q x` for all `x`, `u`. Two implications are proved
here, `Breakdown.CertCell.Certificate.signedCertificateTerminal_of_parts` and
`Breakdown.CertCell.Certificate.complexNodeRealBound_of_parts`.
`NavierStokes.Unforced.CertCell.Certificate` applies them to the proofs of their parts.

## Motivation

The last step of the cell layer is finite dimensional: a quadratic form, the sum of the forms
of the cells, must be nonnegative on the data of all perturbations. The tree certificate
proves this by eliminating variables along a tree. This module states the lemmas of that
argument: the state condition, the terminal test, signed trees, the slack bounds of real and
complex nodes. It serves the cell layer, which derives the coercive estimate of an extended
certificate from a cell system (question `unforced`).

## The idea

A function `Q` on a set `V` has a state if there are a map `z₀` from `V` to finitely many
slaved variables, with `z₀(v₀) = 0`, and a matrix `L`, such that `Ψ(z₀(x) + L u, u) ≤ Q(x)` for
all `x` and all free variables `u`. If moreover `Q(v₀) ≤ 0` and `Ψ` is positive on a subspace of
the right dimension, then `Q ≥ 0` (the terminal test). A signed tree organizes `Ψ` as a sum of
leaf forms. Each node receives the forms of its leaves and the fronts of its children, and
passes on a front; the node inequality says that the front, plus a gain `Σ slackⱼ xⱼ²` on the
pivots of the node, minus a loss `Σ (c · x)²` over the columns of the node, is at most the
input. The slack bounds give the node inequality from weighted row sums of a remainder
matrix, for real symmetric and for complex Hermitian node data.

## Main results

* **definition** `Breakdown.CertCell.Certificate.IsState`: `z₀ v₀ = 0`, and
  `quadValue Ψ (z₀ x + L u, u) ≤ Q x` for all `x`, `u`.
* **definition** `Breakdown.CertCell.Certificate.StateTerminalTest`,
  `Breakdown.CertCell.Certificate.IsIndependentOf`: the terminal test for a form that does not
  depend on a set `E` of slaved variables and is positive on a subspace `P` with
  `|A| ≤ dim P + |E|`.
* **definition** `Breakdown.CertCell.Certificate.SignedTree.totalForm`,
  `Breakdown.CertCell.Certificate.SignedTree.rootForm`,
  `Breakdown.CertCell.Certificate.SignedTree.pivotGain`,
  `Breakdown.CertCell.Certificate.SignedTree.columnLoss`: the sum of the leaf forms; the front
  of the root plus all pivot slacks minus all column squares; the gain and the loss of a node.
* **definition** `Breakdown.CertCell.Certificate.IsSignedTree`,
  `Breakdown.CertCell.Certificate.SignedTreeLowerBound`,
  `Breakdown.CertCell.Certificate.PivotCountPositive`,
  `Breakdown.CertCell.Certificate.SignedCertificateTerminal`: a tree with one root whose nodes
  satisfy the node inequality; the bound of the root form by the total form; the positive
  subspace from the pivot count; and the conclusion `Q ≥ 0`.
* **definition** `Breakdown.CertCell.Certificate.SignedSlackBound`,
  `Breakdown.CertCell.Certificate.ComplexSignedSlackBound`, `Breakdown.CertCell.Coupling.quadForm`
  (in `NavierStokes.Unforced.CertCell.StatementDefs`): the node inequality from weighted row sums of
  the slack remainder, for real symmetric and for Hermitian matrices; `Re(z* M z)`.
* **definition** `Breakdown.CertCell.Certificate.RealRestrictionValue`,
  `Breakdown.CertCell.Certificate.ComplexColumnSplit`,
  `Breakdown.CertCell.Certificate.CoordinateSlack`,
  `Breakdown.CertCell.Certificate.ComplexNodeRealBound`: three identities that rewrite a
  Hermitian form, a complex column and a diagonal slack in real variables, and the resulting
  node inequality in real variables.
* **definition** `Breakdown.CertCell.Certificate.SignedStateCertificate`: finite types of
  slaved and free variables, a base point, a data map, a matrix for the free variables and a
  signed tree.
* **general lemma** `Breakdown.CertCell.Certificate.signedCertificateTerminal_of_parts`,
  `Breakdown.CertCell.Certificate.complexNodeRealBound_of_parts`: `SignedCertificateTerminal`
  from the terminal test, the lower bound of a signed tree and the pivot count;
  `ComplexNodeRealBound` from the Hermitian slack bound and the three identities.

The module has 52 public declarations. The others state node conditions without error
matrices and further steps on states; they are not listed.

* **general lemma** `Breakdown.CertCell.Certificate.formValue_diagonal`,
  `Breakdown.CertCell.Certificate.formValue_sub`, in the last section of the file: basic facts that
  several modules use. Each has its own docstring.

## Relations

`Breakdown.CertCell.Certificate.SignedTree`, the node data and
`Breakdown.CertCell.Certificate.PassesPivotCount` are defined in
`NavierStokes.Unforced.CertCell.StatementDefs`; `Breakdown.CellCert.Finite.quadValue` and
`Breakdown.CellCert.Finite.IsPositiveOn` come from `NavierStokes.Unforced.FracCell.FiniteDefs`.
The seven `Cert` modules prove the propositions, `NavierStokes.Unforced.CertCell.Certificate`
composes them, and `NavierStokes.Unforced.CertCell.CertificateEnclosureStatements` adds the
form with error matrices. `NavierStokes.Unforced.CertCell.TopStatements` builds the signed
state certificate of a tree entry (`Breakdown.CertCell.TreeEntry.certificate`).

## What stays open

The module states propositions and proves two implications between them. The propositions
quantify over all finite index sets and matrices; none of them is a condition on a
certificate.
-/

@[expose] public section

open Matrix Breakdown.CellCert.Finite

noncomputable section

namespace Breakdown.CertCell.Certificate

/-- The property that `z₀` and `L` are a state of `Q` for the form `Ψ` with base point `v₀`:
`z₀ v₀ = 0`, and `quadValue Ψ (z₀ x + L u, u) ≤ Q x` for all `x`, `u`. Here `z₀` maps `V` to the
slaved variables and `u` runs over the free variables. -/
def IsState {V A B : Type*} [Fintype A] [Fintype B] (Q : V → ℝ) (v₀ : V) (z₀ : V → A → ℝ)
    (L : Matrix A B ℝ) (Ψ : Matrix (A ⊕ B) (A ⊕ B) ℝ) : Prop :=
  z₀ v₀ = 0 ∧ ∀ (x : V) (u : B → ℝ), quadValue Ψ (Sum.elim (z₀ x + L *ᵥ u) u) ≤ Q x

def IsIndependentOf {A B : Type*} [Fintype A] [Fintype B] (Ψ : Matrix (A ⊕ B) (A ⊕ B) ℝ)
    (E : Finset A) : Prop :=
  ∀ x y : A ⊕ B → ℝ, (∀ i, i ∉ E → x (Sum.inl i) = y (Sum.inl i)) →
    (∀ j, x (Sum.inr j) = y (Sum.inr j)) → quadValue Ψ x = quadValue Ψ y

def StateTerminalTest : Prop :=
  ∀ (V A B : Type) [Fintype A] [Fintype B] (Q : V → ℝ) (v₀ : V) (z₀ : V → A → ℝ)
    (L : Matrix A B ℝ) (Ψ : Matrix (A ⊕ B) (A ⊕ B) ℝ) (E : Finset A)
    (P : Submodule ℝ (A ⊕ B → ℝ)),
    Q v₀ ≤ 0 → IsState Q v₀ z₀ L Ψ → IsIndependentOf Ψ E →
    Fintype.card A ≤ Module.finrank ℝ P + E.card → IsPositiveOn Ψ P → ∀ x, 0 ≤ Q x

namespace SignedTree

variable {A B : Type} [Fintype A] [Fintype B] (T : SignedTree A B)

def totalForm : Matrix (A ⊕ B) (A ⊕ B) ℝ :=
  haveI := T.leafFintype; ∑ l, T.leafForm l

def pivotGain (ν : T.Node) (x : A ⊕ B → ℝ) : ℝ :=
  ∑ j ∈ T.pivots ν, T.slack ν j * x j ^ 2

open Classical in
def columnLoss (ν : T.Node) (x : A ⊕ B → ℝ) : ℝ :=
  haveI := T.columnFintype
  ∑ c ∈ Finset.univ.filter (fun c => T.columnNode c = ν), (T.column c ⬝ᵥ x) ^ 2

open Classical in
def rootForm : Matrix (A ⊕ B) (A ⊕ B) ℝ :=
  haveI := T.nodeFintype; haveI := T.columnFintype
  T.front T.root + (∑ ν, diagonal (fun j => if j ∈ T.pivots ν then T.slack ν j else 0))
    - ∑ c, vecMulVec (T.column c) (T.column c)

end SignedTree

structure IsSignedTree {A B : Type} [Fintype A] [Fintype B] (T : SignedTree A B) : Prop where
  root_parent : T.parent T.root = none
  only_root : ∀ ν, T.parent ν = none → ν = T.root
  node_bound : ∀ ν (x : A ⊕ B → ℝ),
    quadValue (T.front ν) x + T.pivotGain ν x - T.columnLoss ν x ≤ quadValue (T.nodeInput ν) x

def SignedTreeLowerBound : Prop :=
  ∀ (A B : Type) [Fintype A] [Fintype B] (T : SignedTree A B), IsSignedTree T →
    ∀ x, quadValue T.rootForm x ≤ quadValue T.totalForm x

def PivotCountPositive : Prop :=
  ∀ (A B : Type) [Fintype A] [Fintype B] (T : SignedTree A B), PassesPivotCount T →
    ∃ P : Submodule ℝ (A ⊕ B → ℝ), Fintype.card A ≤ Module.finrank ℝ P ∧ IsPositiveOn T.rootForm P

def SignedCertificateTerminal : Prop :=
  ∀ (V A B : Type) [Fintype A] [Fintype B] (Q : V → ℝ) (v₀ : V) (z₀ : V → A → ℝ)
    (L : Matrix A B ℝ) (T : SignedTree A B), IsSignedTree T → PassesPivotCount T → Q v₀ ≤ 0 →
    IsState Q v₀ z₀ L T.totalForm → ∀ x, 0 ≤ Q x

def TreeCertificateIsSigned : Prop :=
  ∀ (a b : ℕ) (T : TreeCertificate a b), IsTreeCertificate T →
    ∃ S : SignedTree (Fin a) (Fin b), IsSignedTree S ∧
      S.totalForm = (haveI := T.cellFintype; ∑ c, T.cellForm c) + T.globalForm ∧
      ∃ (E : Finset (Fin a)) (P : Submodule ℝ (Fin a ⊕ Fin b → ℝ)), IsIndependentOf S.rootForm E ∧
        a ≤ Module.finrank ℝ P + E.card ∧ IsPositiveOn S.rootForm P

def SignedSlackBound : Prop :=
  ∀ (n p q : Type) [Fintype n] [DecidableEq n] [Fintype p] [Fintype q] (M S : Matrix n n ℝ)
    (pivot : Finset n) (δ w r : n → ℝ) (Fp : Matrix n p ℝ) (Fm : Matrix n q ℝ),
    Mᵀ = M → Sᵀ = S → (∀ j, 0 < w j) →
    (∀ i, w i * ∑ j, |slackRemainder M S pivot δ Fp Fm i j| / w j ≤ r i) →
    ∀ x : n → ℝ, quadValue (S - pivotDiagonal (Finset.univ \ pivot) r) x
        + ∑ j ∈ pivot, (δ j - r j) * x j ^ 2 - ∑ c, (∑ i, Fm i c * x i) ^ 2 ≤ quadValue M x

def ComplexSignedSlackBound : Prop :=
  ∀ (n p q : Type) [Fintype n] [DecidableEq n] [Fintype p] [Fintype q] (M S : Matrix n n ℂ)
    (pivot : Finset n) (δ w r : n → ℝ) (Fp : Matrix n p ℂ) (Fm : Matrix n q ℂ),
    Mᴴ = M → Sᴴ = S → (∀ j, 0 < w j) →
    (∀ i, w i * ∑ j, ‖complexSlackRemainder M S pivot δ Fp Fm i j‖ / w j ≤ r i) →
    ∀ z : n → ℂ, Coupling.quadForm (S - complexDiagonal (Finset.univ \ pivot) r) z
        + ∑ j ∈ pivot, (δ j - r j) * ‖z j‖ ^ 2 - ∑ c, ‖∑ i, star (Fm i c) * z i‖ ^ 2
        ≤ Coupling.quadForm M z

def RealRestrictionValue : Prop :=
  ∀ (n m : Type) [Fintype n] [Fintype m] (E : Matrix n m ℂ) (M : Matrix n n ℂ) (y : m → ℝ),
    quadValue (realRestriction E M) y = Coupling.quadForm M (E *ᵥ ofRealVec y)

def RealRestrictionAdd : Prop :=
  ∀ (n m : Type) [Fintype n] (E : Matrix n m ℂ) (M M' : Matrix n n ℂ),
    realRestriction E (M + M') = realRestriction E M + realRestriction E M'

def ComplexColumnSplit : Prop :=
  ∀ (n m q : Type) [Fintype n] [Fintype m] (E : Matrix n m ℂ) (F : Matrix n q ℂ) (t : ℝ) (y : m → ℝ)
    (c : q), 0 ≤ t →
    t * ‖∑ i, star (F i c) * (E *ᵥ ofRealVec y) i‖ ^ 2
      = (realColumns E t F (Sum.inl c) ⬝ᵥ y) ^ 2 + (realColumns E t F (Sum.inr c) ⬝ᵥ y) ^ 2

def CoordinateSlack : Prop :=
  ∀ (n m : Type) [Fintype n] [Fintype m] [DecidableEq m] (R : CoordinateRealification n m)
    (pivot : Finset n) (s : n → ℝ) (y : m → ℝ), IsCoordinateOn R pivot →
    ∑ j ∈ pivot, s j * ‖(R.matrix *ᵥ ofRealVec y) j‖ ^ 2
      = ∑ k ∈ R.pivotImage pivot, R.slackOn pivot s k * y k ^ 2

def ComplexNodeRealBound : Prop :=
  ∀ (n m p q : Type) [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype p] [Fintype q]
    (R : CoordinateRealification n m) (t : ℝ) (M S : Matrix n n ℂ) (pivot : Finset n)
    (δ w r : n → ℝ) (Fp : Matrix n p ℂ) (Fm : Matrix n q ℂ),
    IsCoordinateOn R pivot → 0 ≤ t → Mᴴ = M → Sᴴ = S → (∀ j, 0 < w j) →
    (∀ i, w i * ∑ j, ‖complexSlackRemainder M S pivot δ Fp Fm i j‖ / w j ≤ r i) →
    ∀ y : m → ℝ,
      quadValue (t • realRestriction R.matrix (S - complexDiagonal (Finset.univ \ pivot) r)) y
        + ∑ k ∈ R.pivotImage pivot, t * R.slackOn pivot (fun j => δ j - r j) k * y k ^ 2
        - ∑ c : q ⊕ q, (realColumns R.matrix t Fm c ⬝ᵥ y) ^ 2
        ≤ quadValue (t • realRestriction R.matrix M) y

structure SignedInvolution (n : Type) where
  perm : Equiv.Perm n
  sign : n → ℝ

structure IsSignedInvolution {n : Type} (σ : SignedInvolution n) : Prop where
  perm_involutive : ∀ i, σ.perm (σ.perm i) = i
  sign_sq : ∀ i, σ.sign i ^ 2 = 1
  sign_perm : ∀ i, σ.sign (σ.perm i) = σ.sign i

namespace SignedInvolution

variable {n : Type} (σ : SignedInvolution n)

def conjVec (u : n → ℂ) : n → ℂ := fun i => (σ.sign i : ℂ) * star (u (σ.perm i))

def conjMatrix (M : Matrix n n ℂ) : Matrix n n ℂ := fun a b =>
  ((σ.sign (σ.perm a) * σ.sign (σ.perm b) : ℝ) : ℂ) * star (M (σ.perm a) (σ.perm b))

end SignedInvolution

def ConjugateFormValue : Prop :=
  ∀ (n : Type) [Fintype n] (σ : SignedInvolution n) (M : Matrix n n ℂ) (u : n → ℂ),
    IsSignedInvolution σ → Coupling.quadForm M (σ.conjVec u) = Coupling.quadForm (σ.conjMatrix M) u

def ConjugateHalfLowerBound : Prop :=
  ∀ (n : Type) [Fintype n] (σ : SignedInvolution n) (M : Matrix n n ℂ)
    (Φ Φ' : (n → ℂ) → ℝ), IsSignedInvolution σ → (∀ u, Φ' (σ.conjVec u) = Φ u) →
    (∀ u, Coupling.quadForm M u ≤ Φ u) → ∀ u, Coupling.quadForm (σ.conjMatrix M) u ≤ Φ' u

def ConjugateOnRealSubspace : Prop :=
  ∀ (n m : Type) [Fintype n] [Fintype m] (σ : SignedInvolution n) (E : Matrix n m ℂ)
    (M : Matrix n n ℂ), IsSignedInvolution σ →
    (∀ y : m → ℝ, σ.conjVec (E *ᵥ ofRealVec y) = E *ᵥ ofRealVec y) →
    ∀ y, quadValue (realRestriction E (σ.conjMatrix M)) y = quadValue (realRestriction E M) y

def StateLowerStep : Prop :=
  ∀ (V A B B' : Type) [Fintype A] [Fintype B] [Fintype B'] (Q : V → ℝ) (v₀ : V) (z₀ : V → A → ℝ)
    (L : Matrix A B ℝ) (Ψ : Matrix (A ⊕ B) (A ⊕ B) ℝ) (Ψ' : Matrix (A ⊕ (B ⊕ B')) (A ⊕ (B ⊕ B')) ℝ),
    IsState Q v₀ z₀ L Ψ →
    (∀ z u u', quadValue Ψ' (Sum.elim z (Sum.elim u u')) ≤ quadValue Ψ (Sum.elim z u)) →
    IsState Q v₀ z₀ (fromCols L 0) Ψ'

def StateChangeStep : Prop :=
  ∀ (V A A' B : Type) [Fintype A] [DecidableEq A] [Fintype A'] [Fintype B] (Q : V → ℝ) (v₀ : V)
    (z₀ : V → A → ℝ) (L : Matrix A B ℝ) (T : Matrix A A' ℝ) (T' : Matrix A B ℝ) (Ti : Matrix A' A ℝ)
    (Ψ : Matrix (A ⊕ B) (A ⊕ B) ℝ) (Ψ' : Matrix (A' ⊕ B) (A' ⊕ B) ℝ),
    IsState Q v₀ z₀ L Ψ → T * Ti = 1 →
    (∀ z u, quadValue Ψ' (Sum.elim z u) ≤ quadValue Ψ (Sum.elim (T *ᵥ z + T' *ᵥ u) u)) →
    IsState Q v₀ (fun x => Ti *ᵥ z₀ x) (Ti * (L - T')) Ψ'

def StateRestrictStep : Prop :=
  ∀ (V A B B' : Type) [Fintype A] [Fintype B] [Fintype B'] (Q : V → ℝ) (v₀ : V) (z₀ : V → A → ℝ)
    (L : Matrix A B ℝ) (E : Matrix B B' ℝ) (Ψ : Matrix (A ⊕ B) (A ⊕ B) ℝ)
    (Ψ' : Matrix (A ⊕ B') (A ⊕ B') ℝ),
    IsState Q v₀ z₀ L Ψ →
    (∀ z u, quadValue Ψ' (Sum.elim z u) ≤ quadValue Ψ (Sum.elim z (E *ᵥ u))) →
    IsState Q v₀ z₀ (L * E) Ψ'

def StateEliminateStep : Prop :=
  ∀ (V A₁ A₂ B : Type) [Fintype A₁] [Fintype A₂] [Fintype B] (Q : V → ℝ) (v₀ : V)
    (z₀ : V → A₁ ⊕ A₂ → ℝ) (L : Matrix (A₁ ⊕ A₂) B ℝ)
    (Ψ : Matrix ((A₁ ⊕ A₂) ⊕ B) ((A₁ ⊕ A₂) ⊕ B) ℝ) (Ψ' : Matrix (A₂ ⊕ B) (A₂ ⊕ B) ℝ),
    IsState Q v₀ z₀ L Ψ →
    (∀ z₁ z₂ u, quadValue Ψ' (Sum.elim z₂ u) ≤ quadValue Ψ (Sum.elim (Sum.elim z₁ z₂) u)) →
    IsState Q v₀ (fun x i => z₀ x (Sum.inr i)) (L.submatrix Sum.inr id) Ψ'

def StateNullFormStep : Prop :=
  ∀ (V A B R : Type) [Fintype A] [Fintype B] [Fintype R] (Q : V → ℝ) (v₀ : V) (z₀ : V → A → ℝ)
    (L : Matrix A B ℝ) (N : Matrix A A ℝ) (Z : Matrix R A ℝ) (Ψ : Matrix (A ⊕ B) (A ⊕ B) ℝ)
    (Ψ' : Matrix (A ⊕ (B ⊕ R)) (A ⊕ (B ⊕ R)) ℝ),
    IsState Q v₀ z₀ L Ψ → (∀ x u, quadValue N (z₀ x + L *ᵥ u) ≤ 0) →
    (∀ x u, Z *ᵥ (z₀ x + L *ᵥ u) = 0) →
    (∀ z u u', quadValue Ψ' (Sum.elim z (Sum.elim u u'))
      ≤ quadValue Ψ (Sum.elim z u) + quadValue N z + 2 * (u' ⬝ᵥ (Z *ᵥ z))) →
    IsState Q v₀ z₀ (fromCols L 0) Ψ'

def StateIdentityStep : Prop :=
  ∀ (V A A' B R : Type) [Fintype A] [Fintype A'] [Fintype B] [Fintype R] (Q : V → ℝ) (v₀ : V)
    (z₀ : V → A → ℝ) (L : Matrix A B ℝ) (C : Matrix A' A ℝ) (Z : Matrix R A ℝ)
    (Ψ : Matrix (A ⊕ B) (A ⊕ B) ℝ) (Ψ' : Matrix (A' ⊕ B) (A' ⊕ B) ℝ),
    IsState Q v₀ z₀ L Ψ → (∀ x u, Z *ᵥ (z₀ x + L *ᵥ u) = 0) →
    (∀ z u, Z *ᵥ z = 0 → quadValue Ψ' (Sum.elim (C *ᵥ z) u) ≤ quadValue Ψ (Sum.elim z u)) →
    IsState Q v₀ (fun x => C *ᵥ z₀ x) (C * L) Ψ'

def copyIndex {A G K : Type*} : A ⊕ (K × G) → A ⊕ G :=
  Sum.elim Sum.inl (fun p => Sum.inr p.2)

def StateUnshareStep : Prop :=
  ∀ (V A G K B X : Type) [Fintype A] [Fintype G] [Fintype K] [Fintype B] [Fintype X] (Q : V → ℝ)
    (v₀ : V) (z₀ : V → A ⊕ G → ℝ) (L : Matrix (A ⊕ G) B ℝ) (Ψ : Matrix ((A ⊕ G) ⊕ B) ((A ⊕ G) ⊕ B) ℝ)
    (Ψ' : Matrix ((A ⊕ (K × G)) ⊕ (B ⊕ X)) ((A ⊕ (K × G)) ⊕ (B ⊕ X)) ℝ),
    IsState Q v₀ z₀ L Ψ →
    (∀ z u χ, quadValue Ψ' (Sum.elim (z ∘ copyIndex) (Sum.elim u χ)) ≤ quadValue Ψ (Sum.elim z u)) →
    IsState Q v₀ (fun x => z₀ x ∘ copyIndex) (fromCols (L.submatrix copyIndex id) 0) Ψ'

def StateGaugeStep : Prop :=
  ∀ (V A₀ J B : Type) [Fintype A₀] [Fintype J] [Fintype B] [DecidableEq J] (Q : V → ℝ) (v₀ : V)
    (z₀ : V → A₀ ⊕ J → ℝ) (L : Matrix (A₀ ⊕ J) B ℝ) (Nm : Matrix (A₀ ⊕ J) J ℝ)
    (Ψ : Matrix ((A₀ ⊕ J) ⊕ B) ((A₀ ⊕ J) ⊕ B) ℝ) (Ψ' : Matrix (A₀ ⊕ B) (A₀ ⊕ B) ℝ),
    IsState Q v₀ z₀ L Ψ → Nm.submatrix Sum.inr id = 1 →
    (∀ z u w, quadValue Ψ (Sum.elim (z + Nm *ᵥ w) u) = quadValue Ψ (Sum.elim z u)) →
    (∀ z u, quadValue Ψ' (Sum.elim z u) ≤ quadValue Ψ (Sum.elim (Sum.elim z 0) u)) →
    IsState Q v₀ (fun x i => (z₀ x - Nm *ᵥ (fun j => z₀ x (Sum.inr j))) (Sum.inl i))
      ((L - Nm * L.submatrix Sum.inr id).submatrix Sum.inl id) Ψ'

def GaugeFromNullVectors : Prop :=
  ∀ (A₀ J C B : Type) [Fintype A₀] [Fintype J] [Fintype C] [Fintype B] [DecidableEq J]
    (Ψ : Matrix ((A₀ ⊕ J) ⊕ B) ((A₀ ⊕ J) ⊕ B) ℝ) (N : Matrix (A₀ ⊕ J) C ℝ) (Ki : Matrix C J ℝ),
    N.submatrix Sum.inr id * Ki = 1 →
    (∀ z u w, quadValue Ψ (Sum.elim (z + N *ᵥ w) u) = quadValue Ψ (Sum.elim z u)) →
    (N * Ki).submatrix Sum.inr id = 1 ∧
      ∀ z u w, quadValue Ψ (Sum.elim (z + (N * Ki) *ᵥ w) u) = quadValue Ψ (Sum.elim z u)

def RowDominantRightInverse : Prop :=
  ∀ (J : Type) [Fintype J] [DecidableEq J] (K : Matrix J J ℝ),
    (∀ k, ∑ j ∈ Finset.univ.erase k, |K k j| < |K k k|) → ∃ Ki : Matrix J J ℝ, K * Ki = 1

def TriangularRightInverse : Prop :=
  ∀ (J : Type) [Fintype J] [DecidableEq J] (K : Matrix J J ℝ) (rank : J → ℕ),
    (∀ k j, j ≠ k → rank k ≤ rank j → K k j = 0) → (∀ k, K k k ≠ 0) →
    ∃ Ki : Matrix J J ℝ, K * Ki = 1

def StateFreeCopyStep : Prop :=
  ∀ (V A B₁ B₂ : Type) [Fintype A] [Fintype B₁] [Fintype B₂] (Q : V → ℝ) (v₀ : V)
    (z₀ : V → A → ℝ) (L : Matrix A (B₁ ⊕ B₂) ℝ) (Ψ : Matrix (A ⊕ (B₁ ⊕ B₂)) (A ⊕ (B₁ ⊕ B₂)) ℝ)
    (Ψt : Matrix (A ⊕ ((B₁ ⊕ B₁) ⊕ B₂)) (A ⊕ ((B₁ ⊕ B₁) ⊕ B₂)) ℝ)
    (Ψ' : Matrix ((A ⊕ B₁) ⊕ ((B₁ ⊕ B₁) ⊕ B₂)) ((A ⊕ B₁) ⊕ ((B₁ ⊕ B₁) ⊕ B₂)) ℝ),
    IsState Q v₀ z₀ L Ψ →
    (∀ z a u, quadValue Ψ (Sum.elim z (Sum.elim a u))
      = quadValue Ψt (Sum.elim z (Sum.elim (Sum.elim a a) u))) →
    (∀ z χ a a' u, quadValue Ψ' (Sum.elim (Sum.elim z χ) (Sum.elim (Sum.elim a a') u))
      = quadValue Ψt (Sum.elim z (Sum.elim (Sum.elim a a') u)) + 2 * (χ ⬝ᵥ (a - a'))) →
    ∃ (z₀' : V → A ⊕ B₁ → ℝ) (L' : Matrix (A ⊕ B₁) ((B₁ ⊕ B₁) ⊕ B₂) ℝ),
      (∀ x i, z₀' x (Sum.inl i) = z₀ x i) ∧
      (∀ (a a' : B₁ → ℝ) (u : B₂ → ℝ) (i : A),
        (L' *ᵥ Sum.elim (Sum.elim a a') u) (Sum.inl i) = (L *ᵥ Sum.elim a u) i) ∧
      IsState Q v₀ z₀' L' Ψ'

open Classical in
structure PassesRealNodeCondition {A B : Type} [Fintype A] [Fintype B] (T : SignedTree A B)
    (ν : T.Node) (D : RealNodeData A B) : Prop where
  input_eq : T.nodeInput ν = D.input
  input_symm : D.inputᵀ = D.input
  base_symm : D.baseᵀ = D.base
  weight_pos : ∀ j, 0 < D.weight j
  row_bound : ∀ i, D.weight i * ∑ j, |(haveI := D.posFintype; haveI := T.columnFintype;
    slackRemainder D.input D.base (T.pivots ν) D.pivotValue D.posColumns (T.nodeColumns ν)) i j|
      / D.weight j ≤ D.radius i
  front_eq : T.front ν = D.base - pivotDiagonal (Finset.univ \ T.pivots ν) D.radius
  slack_le : ∀ j ∈ T.pivots ν, T.slack ν j ≤ D.pivotValue j - D.radius j

open Classical in
structure PassesComplexNodeCondition {A B : Type} [Fintype A] [Fintype B] (T : SignedTree A B)
    (ν : T.Node) (D : ComplexNodeData A B) : Prop where
  coordinates : IsCoordinateOn D.coords D.pivot
  factor_nonneg : 0 ≤ D.factor
  input_self_adjoint : D.inputᴴ = D.input
  base_self_adjoint : D.baseᴴ = D.base
  weight_pos : ∀ j, 0 < D.weight j
  row_bound : ∀ i, D.weight i * (haveI := D.indexFintype; ∑ j,
    ‖(haveI := D.posFintype; haveI := D.negFintype;
      complexSlackRemainder D.input D.base D.pivot D.pivotValue D.posColumns D.negColumns) i j‖
      / D.weight j) ≤ D.radius i
  input_eq : T.nodeInput ν = (haveI := D.indexFintype; D.factor • realRestriction D.coords.matrix D.input)
  front_eq : T.front ν = (haveI := D.indexFintype;
    D.factor • realRestriction D.coords.matrix (D.base - complexDiagonal (Finset.univ \ D.pivot) D.radius))
  pivots_eq : T.pivots ν = D.coords.pivotImage D.pivot
  slack_le : ∀ k ∈ T.pivots ν,
    T.slack ν k ≤ D.factor * D.coords.slackOn D.pivot (fun j => D.pivotValue j - D.radius j) k
  columns : ∃ e : D.Neg ⊕ D.Neg → T.Column, Function.Injective e ∧ ∀ c,
    T.columnNode (e c) = ν ∧
      T.column (e c) = (haveI := D.indexFintype; realColumns D.coords.matrix D.factor D.negColumns c)

def PassesNodeCondition {A B : Type} [Fintype A] [Fintype B] (T : SignedTree A B) (ν : T.Node) : Prop :=
  (∃ D : RealNodeData A B, PassesRealNodeCondition T ν D) ∨
    ∃ D : ComplexNodeData A B, PassesComplexNodeCondition T ν D

/-- The data of a signed state certificate on a set `V`. They are finite types of slaved and free
variables, a base point, a data map, a matrix for the free variables and a signed tree. -/
structure SignedStateCertificate (V : Type) where
  Slaved : Type
  slavedFintype : Fintype Slaved
  Free : Type
  freeFintype : Fintype Free
  basePoint : V
  data : V → Slaved → ℝ
  freeMap : Matrix Slaved Free ℝ
  tree : SignedTree Slaved Free

structure IsSignedStateCertificate {V : Type} (Q : V → ℝ) (C : SignedStateCertificate V) :
    Prop where
  base_value : Q C.basePoint ≤ 0
  state : (haveI := C.slavedFintype; haveI := C.freeFintype;
    IsState Q C.basePoint C.data C.freeMap C.tree.totalForm)
  root_parent : C.tree.parent C.tree.root = none
  only_root : ∀ ν, C.tree.parent ν = none → ν = C.tree.root
  node_conditions : ∀ ν, (haveI := C.slavedFintype; haveI := C.freeFintype; PassesNodeCondition C.tree ν)
  pivot_count : (haveI := C.slavedFintype; haveI := C.freeFintype; PassesPivotCount C.tree)

def StateCertificateNonneg : Prop :=
  ∀ (V : Type) (Q : V → ℝ) (C : SignedStateCertificate V), IsSignedStateCertificate Q C →
    ∀ x, 0 ≤ Q x

structure CertificateLayerHolds : Prop where
  terminal_test : StateTerminalTest
  tree_lower : SignedTreeLowerBound
  pivot_count : PivotCountPositive
  certificate_terminal : SignedCertificateTerminal
  tree_is_signed : TreeCertificateIsSigned
  slack_real : SignedSlackBound
  slack_complex : ComplexSignedSlackBound
  real_restriction : RealRestrictionValue
  real_restriction_add : RealRestrictionAdd
  column_split : ComplexColumnSplit
  coordinate_slack : CoordinateSlack
  complex_node : ComplexNodeRealBound
  conjugate_value : ConjugateFormValue
  conjugate_lower : ConjugateHalfLowerBound
  conjugate_real : ConjugateOnRealSubspace
  step_lower : StateLowerStep
  step_change : StateChangeStep
  step_restrict : StateRestrictStep
  step_eliminate : StateEliminateStep
  step_null : StateNullFormStep
  step_identity : StateIdentityStep
  step_unshare : StateUnshareStep
  step_gauge : StateGaugeStep
  gauge_null_vectors : GaugeFromNullVectors
  row_dominant : RowDominantRightInverse
  triangular_inverse : TriangularRightInverse
  step_free_copy : StateFreeCopyStep
  state_certificate : StateCertificateNonneg

theorem signedCertificateTerminal_of_parts (h₁ : StateTerminalTest) (h₂ : SignedTreeLowerBound)
    (h₃ : PivotCountPositive) : SignedCertificateTerminal := by
  intro V A B _ _ Q v₀ z₀ L T hT hP hQ hS
  obtain ⟨P, hcard, hpos⟩ := h₃ A B T hP
  refine h₁ V A B Q v₀ z₀ L T.rootForm ∅ P hQ
    ⟨hS.1, fun x u => (h₂ A B T hT _).trans (hS.2 x u)⟩ ?_ (by simpa using hcard) hpos
  intro x y hx hy
  have hxy : x = y := by
    funext i
    cases i with
    | inl i => exact hx i (by simp)
    | inr j => exact hy j
  rw [hxy]

theorem complexNodeRealBound_of_parts (h₁ : ComplexSignedSlackBound) (h₂ : RealRestrictionValue)
    (h₃ : ComplexColumnSplit) (h₄ : CoordinateSlack) : ComplexNodeRealBound := by
  intro n m p q _ _ _ _ _ _ R t M S pivot δ w r Fp Fm hR ht hM hS hw hr y
  have key := h₁ n p q M S pivot δ w r Fp Fm hM hS hw hr (R.matrix *ᵥ ofRealVec y)
  have hsmul : ∀ N : Matrix m m ℝ, quadValue (t • N) y = t * quadValue N y := by
    intro N
    simp only [quadValue, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hslack : ∑ k ∈ R.pivotImage pivot, t * R.slackOn pivot (fun j => δ j - r j) k * y k ^ 2
      = t * ∑ j ∈ pivot, (δ j - r j) * ‖(R.matrix *ᵥ ofRealVec y) j‖ ^ 2 := by
    have hc := h₄ n m R pivot (fun j => δ j - r j) y hR
    rw [hc, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hcol : ∑ c : q ⊕ q, (realColumns R.matrix t Fm c ⬝ᵥ y) ^ 2
      = t * ∑ c, ‖∑ i, star (Fm i c) * (R.matrix *ᵥ ofRealVec y) i‖ ^ 2 := by
    rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => (h₃ n m q R.matrix Fm t y c ht).symm
  rw [hsmul, hsmul, h₂, h₂, hslack, hcol]
  have hk := mul_le_mul_of_nonneg_left key ht
  linarith

end Breakdown.CertCell.Certificate

/-! ### Lemmas shared by several modules -/

namespace Breakdown.CertCell.Certificate

section

open Matrix

/-- For a finite set `P` of indices, `g : n → ℝ` and `z : n → ℂ`,
`complexFormValue (complexDiagonal P g) z = ∑ j ∈ P, g j * ‖z j‖ ^ 2`. Here
`complexFormValue M z` is the real part of `star z ⬝ᵥ M *ᵥ z`, and `complexDiagonal P g` is the
diagonal matrix with the entries `g j` for `j ∈ P` and `0` for the other `j`. -/
theorem formValue_diagonal {n : Type*} [Fintype n] [DecidableEq n]
    (P : Finset n) (g : n → ℝ) (z : n → ℂ) :
    Coupling.quadForm (Certificate.complexDiagonal P g) z = ∑ j ∈ P, g j * ‖z j‖ ^ 2 := by
  have hd : Certificate.complexDiagonal P g = diagonal (fun j => (((if j ∈ P then g j else 0 : ℝ)) : ℂ)) := by
    unfold Certificate.complexDiagonal pivotDiagonal
    rw [Matrix.diagonal_map (by simp)]
  have hterm : ∀ j, (star (z j) * ((((if j ∈ P then g j else 0 : ℝ)) : ℂ) * z j)).re
      = (if j ∈ P then g j else 0) * ‖z j‖ ^ 2 := fun j => by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [hd]
  simp only [Coupling.quadForm, mulVec_diagonal, dotProduct, Complex.re_sum, Pi.star_apply, hterm]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ P)]
  rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
  have h0 : ∑ j ∈ Finset.univ.filter (fun j => j ∉ P), (if j ∈ P then g j else 0) * ‖z j‖ ^ 2 = 0 :=
    Finset.sum_eq_zero fun j hj => by simp [(Finset.mem_filter.1 hj).2]
  rw [h0, add_zero]
  exact Finset.sum_congr rfl fun j hj => by simp [hj]

/-- The form `complexFormValue M z`, the real part of `star z ⬝ᵥ M *ᵥ z`, is compatible with
subtraction of matrices:
`complexFormValue (M - N) z = complexFormValue M z - complexFormValue N z`. -/
theorem formValue_sub {n : Type*} [Fintype n] (M N : Matrix n n ℂ) (z : n → ℂ) :
    Coupling.quadForm (M - N) z = Coupling.quadForm M z - Coupling.quadForm N z := by
  simp [Coupling.quadForm, sub_mulVec, dotProduct_sub]

end

end Breakdown.CertCell.Certificate
