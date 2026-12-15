module

public import Upstream.PDEAtlas.Analysis.Scalar.ClippedIncrease
public import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic

/-!
# A common nonlinear price after a finite signed minimum

## Motivation
When does a corrected product price preserve the strict margin on all children of a cell?

## The idea
The signed linear gaps vary with the child, but the product price does not. Subtract it once
from their minimum. The visible increase is clipped by the competing price. If only one
price is sound, pay its full difference from the reference instead.

## Main results
* `clipped_parent_gap_iff` (all): either local debit may preserve the margin.
* `exists_uniform_clipped_parent_reserve` (all): the tests give one reserve for a finite cover.
* `child_gap_of_sound_price` (all): paying one sound branch needs no competing enclosure.

## Relations
Uses `min_add_sub_min_eq` and `Finset.lt_inf'_iff` for a common coarse price.

## What stays open
The signed linear gap and at least one usable product enclosure on the physical cell.
-/

public section

namespace PDE.Analysis

/-- Test a strict margin after repairing a coarse product. Either clipping by the direct price
or the increase of the weighted price can pay; the linear gap is paired on each child. -/
theorem clipped_parent_gap_iff {ι : Type*} {children : Finset ι} (hc : children.Nonempty)
    (linear : ι → ℝ) (fixed scale cap price rise target : ℝ) (hs : 0 ≤ scale) (hd : 0 ≤ rise) :
    let gap := children.inf' hc linear - fixed - scale * min cap price
    (∀ child ∈ children, target < linear child - fixed - scale * min cap (price + rise)) ↔
      scale * rise < gap - target ∨ scale * max 0 (cap - price) < gap - target := by
  intro gap
  have visible := min_add_sub_min_eq (cap := cap) (price := price) hd
  have scaled := congrArg (scale * ·) visible
  rw [mul_sub, mul_min_of_nonneg rise (max 0 (cap - price)) hs] at scaled
  rw [← min_lt_iff]
  constructor
  · intro all
    have low : target + fixed + scale * min cap (price + rise) < children.inf' hc linear :=
      (Finset.lt_inf'_iff hc).mpr fun child member ↦ by linarith [all child member]
    dsimp [gap]; linarith
  · intro pay child member
    dsimp [gap] at pay
    linarith [children.inf'_le linear member]

/-- Local strict tests on a finite cover yield a single positive reserve. Its size is the
smallest corrected parent surplus; no global choice of a winning price is needed. -/
theorem exists_uniform_clipped_parent_reserve {ι κ : Type*} {parents : Finset ι}
    (hp : parents.Nonempty) (children : ι → Finset κ) (hc : ∀ p, (children p).Nonempty)
    (linear : ι → κ → ℝ) (fixed scale cap price rise : ι → ℝ) (target : ℝ)
    (hs : ∀ p ∈ parents, 0 ≤ scale p) (hd : ∀ p ∈ parents, 0 ≤ rise p)
    (pay : ∀ p ∈ parents,
      let gap := (children p).inf' (hc p) (linear p) - fixed p - scale p * min (cap p) (price p)
      scale p * rise p < gap - target ∨ scale p * max 0 (cap p - price p) < gap - target) :
    ∃ reserve > 0, ∀ p ∈ parents, ∀ child ∈ children p,
      target + reserve ≤ linear p child - fixed p - scale p * min (cap p) (price p + rise p) := by
  let surplus p child := linear p child - fixed p - scale p * min (cap p) (price p + rise p) -
    target
  let localMin p := (children p).inf' (hc p) (surplus p)
  refine ⟨parents.inf' hp localMin, (Finset.lt_inf'_iff hp).mpr ?_, ?_⟩
  · intro p member
    have all := (clipped_parent_gap_iff (hc p) (linear p) (fixed p) (scale p) (cap p) (price p)
      (rise p) target (hs p member) (hd p member)).mpr (pay p member)
    exact (Finset.lt_inf'_iff (hc p)).mpr fun child hchild ↦ sub_pos.mpr (all child hchild)
  · intro p member child hchild
    have bound := (parents.inf'_le localMin member).trans ((children p).inf'_le (surplus p) hchild)
    dsimp only [surplus] at bound
    linarith

/-- One sound branch is enough if its full price above the reference fits a certified parent
reserve. No validity or ordering of the reference price or discarded branch is required. -/
theorem child_gap_of_sound_price {ι : Type*} {children : Finset ι} (hc : children.Nonempty)
    (linear : ι → ℝ) {fixed scale reference lower target branch physical : ℝ}
    (hs : 0 ≤ scale) (old : lower ≤ children.inf' hc linear - fixed - scale * reference)
    (sound : physical ≤ branch) (pay : scale * (branch - reference) < lower - target)
    {child : ι} (member : child ∈ children) : target < linear child - fixed - scale * physical := by
  rw [mul_sub] at pay
  linarith [children.inf'_le linear member, mul_le_mul_of_nonneg_left sound hs]

end PDE.Analysis
