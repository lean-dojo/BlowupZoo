module

public import PDE.Numerics.Certificates.TensorSplineNodes.Vanishing

/-!
# Finite reconstructions of stored tensor fields

## Motivation
Which cell and support tests survive real interpolation of rational coefficient tensors?

## The idea
Keep the scalar coefficients outside the stored spatial levels. On a common cell replace
each term by its polynomial there. Beyond a common knot bound every summand vanishes.

## Main results
* `Reconstruction.eval_eq_piece` (family): agreement on the closed cell.
* `Reconstruction.contDiff_piece` (all): regularity of this single branch in smooth coordinates.
* `Reconstruction.eval_eq_zero` (family): the two coordinate support tests.

## Relations
Uses `mixedDeriv_field_eq`, `field_eq_zero_of_le_fst` and `field_eq_zero_of_le_snd`.
The reconstructed first cell and exterior identify the Poisson error of a stored response.

## What stays open
The common-cell and support tests concern the supplied levels, not arbitrary physical fields.
-/

@[expose] public noncomputable section

open Set

namespace CAS.Numerics.TensorSpline

/-- A finite family of stored spatial tensors with scalar coefficients indexed by `T`.
The weights in the second coordinate and the interpolation coefficients may be real. -/
structure Reconstruction (T : Type*) where
  count : ℕ
  orderIndex : Fin count → ℕ
  depth : Fin count → ℕ
  level : Fin count → ℕ → Level
  weight : Fin count → ℝ → ℝ
  coeff : Fin count → T → ℝ

namespace Reconstruction

variable {T : Type*} (data : Reconstruction T)

/-- Reconstruct at `t` from the original spatial fields. -/
def eval (t : T) (x y : ℝ) : ℝ :=
  ∑ i, data.coeff i t * field (data.orderIndex i) (data.depth i) (data.level i) (data.weight i) x y

/-- The same sum with each spatial field replaced by its branch on one rectangle. -/
def piece (a b c d : ℝ) (t : T) (x y : ℝ) : ℝ :=
  ∑ i, data.coeff i t * cellField (data.orderIndex i) (data.depth i) (data.level i)
    (data.weight i) a b c d x y

/-- No active term of a contributing tensor crosses an interior knot of this rectangle. -/
def Separated (a b c d : ℝ) : Prop := ∀ i, ∀ m < data.depth i,
  (∀ j < (data.level i m).rows, ∀ term ∈ (data.level i m).xModes j,
    term.Separated (data.orderIndex i) (data.level i m).xKnots a b) ∧
  (∀ j < (data.level i m).cols, ∀ term ∈ (data.level i m).yModes j,
    term.Separated (data.orderIndex i) (data.level i m).yKnots c d)

/-- On the closed rectangle the single-cell extension has exactly the physical values.
This statement does not continue the interpolant across any knot. -/
theorem eval_eq_piece {a b c d x y : ℝ} (hw : ∀ i, ContDiff ℝ (data.orderIndex i) (data.weight i))
    (hsep : data.Separated a b c d) (hab : a < b) (hcd : c < d)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc c d) (t : T) :
    data.eval t x y = data.piece a b c d t x y := by
  refine Finset.sum_congr rfl fun i _ ↦ congrArg (data.coeff i t * ·) ?_
  simpa only [mixedDeriv, iteratedDeriv_zero] using mixedDeriv_field_eq (hw i) hab hcd
    (fun m hm ↦ (hsep i m hm).1) (fun m hm ↦ (hsep i m hm).2)
    (Nat.zero_le _) (Nat.zero_le _) hx hy

/-- The branch on a single rectangle is as smooth as the weights and the coordinates;
this regularity need not hold for the joined physical spline. -/
theorem contDiff_piece {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : WithTop ℕ∞}
    (hw : ∀ i, ContDiff ℝ k (data.weight i)) {horizontal vertical : E → ℝ}
    (hx : ContDiff ℝ k horizontal) (hy : ContDiff ℝ k vertical) (a b c d : ℝ) (t : T) :
    ContDiff ℝ k (fun p ↦ data.piece a b c d t (horizontal p) (vertical p)) := by
  unfold piece cellField
  refine ContDiff.sum fun i _ ↦ contDiff_const.mul (ContDiff.sum fun m _ ↦
    ContDiff.sum fun j _ ↦ ContDiff.sum fun l _ ↦ ?_)
  exact (contDiff_const.mul ((PDE.Analysis.contDiff_polynomial_eval _).comp hx)).mul
    (((hw i).comp hy).mul ((PDE.Analysis.contDiff_polynomial_eval _).comp hy))

/-- Vanishing of the reconstructed field outside the two coordinate cutoffs. -/
def VanishesOutside (X Y : ℚ) : Prop :=
  ∀ t x y, (X : ℝ) ≤ x ∨ (Y : ℝ) ≤ y → data.eval t x y = 0

/-- The stored coordinate tests, with strictly increasing knot sequences in both variables. -/
def ExteriorTests (X Y : ℚ) : Prop := ∀ i, ∀ m < data.depth i,
  StrictMono (data.level i m).xKnots ∧ StrictMono (data.level i m).yKnots ∧
    (data.level i m).xVanishesFrom (data.orderIndex i) X = true ∧
    (data.level i m).yVanishesFrom (data.orderIndex i) Y = true

/-- If either upper support test applies, every stored field in the reconstruction vanishes. -/
theorem eval_eq_zero {X Y : ℚ} (htest : data.ExteriorTests X Y) {x y : ℝ}
    (hout : (X : ℝ) ≤ x ∨ (Y : ℝ) ≤ y) (t : T) : data.eval t x y = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  apply mul_eq_zero_of_right
  rcases hout with hx | hy
  · exact field_eq_zero_of_le_fst (fun m hm ↦ (htest i m hm).1)
      (fun m hm ↦ (htest i m hm).2.2.1) hx _
  · exact field_eq_zero_of_le_snd (fun m hm ↦ (htest i m hm).2.1)
      (fun m hm ↦ (htest i m hm).2.2.2) _ hy

/-- The levelwise support checks imply semantic support for every time coefficient. -/
theorem ExteriorTests.vanishesOutside {X Y : ℚ} {data : Reconstruction T}
    (h : data.ExteriorTests X Y) : data.VanishesOutside X Y :=
  fun t _ _ hout ↦ data.eval_eq_zero h hout t

end Reconstruction
end CAS.Numerics.TensorSpline
