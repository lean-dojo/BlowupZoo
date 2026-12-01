/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Known.Pieces

/-!
# The known force as a finite sum of named terms

The known forcing `f_p^known` of (3.36) collects the previous corrector's linear term, the
previous pressure, and the quadratic terms of (3.35) with all coefficients already constructed.
Splitting each velocity coefficient into the pieces `A`, `B`, `C` of `KnownPiece` turns the
quadratic terms into nine slow products and nine fast products. Five of the fast products vanish
identically: `A` is orthogonal to the normal, so it drops out on the left, and `B` does not
depend on the angle, so it drops out on the right. The fifteen surviving kinds are the
constructors of `KnownTerm`, and `knownForce_eq_term_sum` writes the known force as the sum of
their raw fields over `15 (p+2)²` indices. This is exact algebra on the sliced jets, with no
estimates.

## Main definitions

* `KnownTerm`: the fifteen kinds of summand in the known force.
* `KnownTerm.raw`: the field of one known term at a grade pair.
* `knownTermIndices`: the index set of the known force sum.

## Main results

* `knownTermIndices_card`: the sum has `15 (p+2)²` indices.
* `knownForce_eq_term_sum`: the known force is minus the sum of the raw known terms.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.5.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.3, 1.4 and 9.
-/

public section

noncomputable section

namespace Euler.PacketCylinderField

open Set Finset Euler.PacketPointJets Euler.PacketProfileRecursion Euler.FiniteGrades

/-- A sum over the three known pieces, written out. -/
private theorem sum_knownPiece {E : Type*} [AddCommMonoid E] (f : KnownPiece → E) :
    ∑ k, f k = f .high + f .mean + f .corrector := by
  have hu : (univ : Finset KnownPiece) = {.high, .mean, .corrector} := by decide
  rw [hu]
  simp [add_assoc]

/-- The fifteen kinds of summand in the known force: the previous linear
and pressure terms, nine slow products and the four fast products
`BA`, `BC`, `CA`, `CC`. The undetermined term `-(B_p · m) ∂_θ A_1` of
(3.36) is not among them. -/
inductive KnownTerm where
  /-- The linear strain term of the previous corrector `C_{p-1}`. -/
  | previousLinear
  /-- The pressure term of the previous order. -/
  | previousPressure
  /-- The slow product of the pieces `left` and `right`. -/
  | slow (left right : KnownPiece)
  /-- The fast product of the mean piece with the oscillatory piece. -/
  | fastMeanHigh
  /-- The fast product of the mean piece with the corrector. -/
  | fastMeanCorrector
  /-- The fast product of the corrector with the oscillatory piece. -/
  | fastCorrectorHigh
  /-- The fast product of the corrector with itself. -/
  | fastCorrectorCorrector
  deriving DecidableEq, Fintype

/-- There are fifteen kinds of known term. -/
private theorem card_knownTerm : Fintype.card KnownTerm = 15 := by decide

/-- A sum over the known term kinds, written out. -/
private theorem sum_knownTerm {E : Type*} [AddCommMonoid E] (f : KnownTerm → E) :
    ∑ k, f k = f .previousLinear + f .previousPressure +
      (∑ l : KnownPiece, ∑ r : KnownPiece, f (.slow l r)) +
      f .fastMeanHigh + f .fastMeanCorrector + f .fastCorrectorHigh + f .fastCorrectorCorrector :=
          by
  have hu : (univ : Finset KnownTerm) =
      {.previousLinear, .previousPressure, .slow .high .high, .slow .high .mean,
       .slow .high .corrector, .slow .mean .high, .slow .mean .mean, .slow .mean .corrector,
       .slow .corrector .high, .slow .corrector .mean, .slow .corrector .corrector,
       .fastMeanHigh, .fastMeanCorrector, .fastCorrectorHigh, .fastCorrectorCorrector} := by decide
  rw [hu]
  simp [sum_knownPiece, add_assoc]

namespace KnownTerm

/-- The field of one known term at the grade pair `(i, j)`. The linear and
pressure terms sit at `(0, 0)`, the slow products at `i + j = p` and the
fast products at `i + j = p + 1`, as in (3.35); every other pair gives zero.
-/
@[expose] def raw (k : KnownTerm) (O : Operators) (p : ℕ) (a : ℕ → Profile)
    (i j : ℕ) : VectorField := fun z ↦
  match k with
  | .previousLinear => if i=0 ∧ j=0 then
      linearPart (O.strain z) (slicedJet O.interval (a (p-1)).corrector z) else 0
  | .previousPressure => if i=0 ∧ j=0 then
      slowPressure (O.inverseFrame z) (pressureJet (a (p-1)).highPressure z) else 0
  | .slow l r => if i+j=p then
      slowAdvection (O.inverseFrame z) (l.jet O p a z i) (r.jet O p a z j) else 0
  | .fastMeanHigh => if i+j=p+1 then
      fastAdvection (O.normal z) (KnownPiece.mean.jet O p a z i)
          (KnownPiece.high.jet O p a z j) else 0
  | .fastMeanCorrector => if i+j=p+1 then
      fastAdvection (O.normal z) (KnownPiece.mean.jet O p a z i)
          (KnownPiece.corrector.jet O p a z j) else 0
  | .fastCorrectorHigh => if i+j=p+1 then
      fastAdvection (O.normal z) (KnownPiece.corrector.jet O p a z i)
          (KnownPiece.high.jet O p a z j) else 0
  | .fastCorrectorCorrector => if i+j=p+1 then
      fastAdvection (O.normal z) (KnownPiece.corrector.jet O p a z i)
          (KnownPiece.corrector.jet O p a z j) else 0

/-- Whether a term kind is one of the two fast products with a mean left factor, which have zero
angular mean by periodicity. -/
@[expose] def zeroMean (k : KnownTerm) : Bool :=
  match k with
  | .fastMeanHigh | .fastMeanCorrector => true
  | _ => false

/-- Whether a term kind is the pure mean slow product, which is constant in angle. -/
@[expose] def meanOnly (k : KnownTerm) : Bool :=
  match k with
  | .slow .mean .mean => true
  | _ => false

end KnownTerm

/-- A known term kind together with a grade pair. -/
abbrev KnownTermIndex := KnownTerm × (ℕ × ℕ)

/-- The index set of the known force sum: every kind with both grades below
`p + 2`. -/
@[expose] def knownTermIndices (p : ℕ) : Finset KnownTermIndex :=
  Finset.univ.product ((Finset.range (p+2)).product (Finset.range (p+2)))

/-- The known force sum has `15 (p+2)²` indices. -/
private theorem knownTermIndices_card (p : ℕ) :
    (knownTermIndices p).card = 15*(p+2)^2 := by
  have h₁ := Finset.card_product (Finset.univ : Finset KnownTerm)
    ((Finset.range (p+2)).product (Finset.range (p+2)))
  have h₂ := Finset.card_product (Finset.range (p+2)) (Finset.range (p+2))
  change (knownTermIndices p).card = _ at h₁
  change ((Finset.range (p+2)).product (Finset.range (p+2))).card = _ at h₂
  rw [h₁, h₂, Finset.card_univ, card_knownTerm, Finset.card_range]
  ring

/-- The index count plus one is at most `100 (p+2)²`. -/
theorem knownTermIndices_card_room (p : ℕ) :
    (knownTermIndices p).card+1 ≤ 100*(p+2)^2 := by
  rw [knownTermIndices_card]
  have hs : 0 < (p+2)^2 := by positivity
  omega

/-- The sum of the raw known terms is the previous linear and pressure terms
plus the slow convolutions and the four fast convolutions. -/
private theorem sum_knownTerm_raw (O : Operators) (p : ℕ) (a : ℕ → Profile) (z : Domain) :
    (∑ q ∈ knownTermIndices p, q.1.raw O p a q.2.1 q.2.2 z) =
      linearPart (O.strain z) (slicedJet O.interval (a (p-1)).corrector z) +
      slowPressure (O.inverseFrame z) (pressureJet (a (p-1)).highPressure z) +
      (∑ l : KnownPiece, ∑ r : KnownPiece,
        convolution (p+1) (slowAdvection (O.inverseFrame z))
          (l.jet O p a z) (r.jet O p a z) p) +
      convolution (p+1) (fastAdvection (O.normal z))
        (KnownPiece.mean.jet O p a z) (KnownPiece.high.jet O p a z) (p+1) +
      convolution (p+1) (fastAdvection (O.normal z))
        (KnownPiece.mean.jet O p a z) (KnownPiece.corrector.jet O p a z) (p+1) +
      convolution (p+1) (fastAdvection (O.normal z))
        (KnownPiece.corrector.jet O p a z) (KnownPiece.high.jet O p a z) (p+1) +
      convolution (p+1) (fastAdvection (O.normal z))
        (KnownPiece.corrector.jet O p a z) (KnownPiece.corrector.jet O p a z) (p+1) := by
  simp [knownTermIndices, sum_product, sum_knownTerm, KnownTerm.raw, ite_and, convolution]

/-- A convolution of two piece sums is the sum of the nine convolutions of
pieces. -/
private theorem convolution_sum_pieces (M n : ℕ)
    (B : VectorJet →ₗ[ℝ] VectorJet →ₗ[ℝ] ℝ^3) (u : KnownPiece → ℕ → VectorJet) :
    convolution M B (fun i ↦ ∑ k, u k i) (fun i ↦ ∑ k, u k i) n =
      ∑ l : KnownPiece, ∑ r : KnownPiece, convolution M B (u l) (u r) n := by
  simp only [sum_knownPiece]
  unfold convolution
  simp only [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  split_ifs <;> simp only [map_add, LinearMap.add_apply, add_zero]
  abel

/-- Of the nine fast piece convolutions only `BA`, `BC`, `CA`, `CC` survive,
since `A` is tangent to the normal and `B` is constant in angle. -/
private theorem fast_pieces_reduced (M n : ℕ) (m : ℝ^3)
    (u : KnownPiece → ℕ → VectorJet)
    (ha : ∀ i, inner ℝ m (u .high i).1 = 0)
    (hb : ∀ i, (u .mean i).2 angleDirection = 0) :
    (∑ l : KnownPiece, ∑ r : KnownPiece, convolution M (fastAdvection m) (u l) (u r) n) =
      convolution M (fastAdvection m) (u .mean) (u .high) n +
      convolution M (fastAdvection m) (u .mean) (u .corrector) n +
      convolution M (fastAdvection m) (u .corrector) (u .high) n +
      convolution M (fastAdvection m) (u .corrector) (u .corrector) n := by
  have hl (r : KnownPiece) : convolution M (fastAdvection m) (u .high) (u r) n = 0 := by
    unfold convolution
    apply sum_eq_zero
    intro i _
    apply sum_eq_zero
    intro j _
    simp only [fastAdvection_tangent_left m _ _ (ha i), ite_self]
  have hr (l : KnownPiece) : convolution M (fastAdvection m) (u l) (u .mean) n = 0 := by
    unfold convolution
    apply sum_eq_zero
    intro i _
    apply sum_eq_zero
    intro j _
    simp only [fastAdvection_angleConstant_right m _ _ (hb j), ite_self]
  simp only [sum_knownPiece, hl, hr, zero_add, add_zero]
  abel

/-- Exact raw known force, with all identically zero fast interactions removed. -/
theorem knownForce_eq_term_sum (O : Operators) (p : ℕ) (hp : 2 ≤ p)
    (a : ℕ → Profile) (hc : (a 0).corrector = 0) (hB₁ : (a 1).mean = 0)
    (z : Domain)
    (ha : ∀ i, inner ℝ (O.normal z) (KnownPiece.high.jet O p a z i).1 = 0)
    (hb : ∀ i, (KnownPiece.mean.jet O p a z i).2 angleDirection = 0) :
    knownForce O p a z = -(∑ q ∈ knownTermIndices p, q.1.raw O p a q.2.1 q.2.2 z) := by
  have hu : knownJets O p a z = fun i ↦ ∑ k : KnownPiece, k.jet O p a z i := by
    funext i
    rw [sum_knownPiece]
    exact knownJets_eq_pieces O p hp a hc hB₁ z i
  rw [sum_knownTerm_raw]
  unfold knownForce nonlinearGrade
  rw [hu, convolution_sum_pieces, convolution_sum_pieces,
    fast_pieces_reduced _ _ _ _ ha hb]
  abel

end Euler.PacketCylinderField
