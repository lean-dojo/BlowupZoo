module

public import PDE.Analysis.Approximation.FiniteSubdivision

/-!
# Bounds on a finite rectangle of cells

## Motivation
When do cell bounds apply to every point of a rectangle?

## The idea
Bracket each coordinate separately by adjacent knots of its prefix; apply just that cell’s price.

## Main results
* `le_of_rectangle_prefix` (all): a uniform upper price for the entries bounds the field on
  the entire endpoint rectangle, including shared edges.
* `exists_mem_retained_rectangle` (all): an exterior point has an unmasked bracketing cell.

## Relations
Uses `Monotone.exists_mem_Icc_adjacent` in `FrozenProfile.numericalVelocity_near_le_of_cells`.

## What stays open
The field, knot lists and cellwise comparisons are inputs.
-/

@[expose] public noncomputable section

namespace PDE.Analysis

/-- A cellwise upper bound on two finite knot prefixes bounds every point of the enclosed
rectangle, including a knot or the far corner. Each cell keeps its own recorded price. -/
theorem le_of_rectangle_prefix {α β γ : Type*} [LinearOrder α] [LinearOrder β] [Preorder γ]
    {m n : ℕ} {a : Fin (m + 2) → α} {b : Fin (n + 2) → β} (ha : Monotone a) (hb : Monotone b)
    {f : α → β → γ} {price : Fin (m + 1) → Fin (n + 1) → γ} {bound : γ}
    (cell : ∀ i j, ∀ x ∈ Set.Icc (a i.castSucc) (a i.succ),
      ∀ y ∈ Set.Icc (b j.castSucc) (b j.succ), f x y ≤ price i j)
    (cap : ∀ i j, price i j ≤ bound) {x : α} {y : β}
    (hx : x ∈ Set.Icc (a 0) (a (Fin.last (m + 1))))
    (hy : y ∈ Set.Icc (b 0) (b (Fin.last (n + 1)))) : f x y ≤ bound := by
  obtain ⟨i, hi⟩ := ha.exists_mem_Icc_adjacent hx
  obtain ⟨j, hj⟩ := hb.exists_mem_Icc_adjacent hy
  exact (cell i j x hi y hj).trans (cap i j)

/-- Beyond the left knot of a specified cell, bracketing never needs an earlier cell.
At equality the specified cell itself is available, also for a non-strict knot list. -/
theorem exists_mem_adjacent_suffix {α : Type*} [LinearOrder α] {m : ℕ}
    {a : Fin (m + 2) → α} (ha : Monotone a) (first : Fin (m + 1)) {x : α}
    (hx : x ∈ Set.Icc (a first.castSucc) (a (Fin.last (m + 1)))) :
    ∃ i ≥ first, x ∈ Set.Icc (a i.castSucc) (a i.succ) := by
  obtain ⟨i, hi⟩ := ha.exists_mem_Icc_adjacent ⟨(ha (Fin.zero_le _)).trans hx.1, hx.2⟩
  rcases le_total first i with h | h
  · exact ⟨i, h, hi⟩
  · exact ⟨first, le_rfl, hx.1, hi.2.trans (ha (Fin.succ_le_succ_iff.mpr h))⟩

/-- Outside an open square or rectangle, at least one cell index is beyond the masked prefix.
The lower endpoint of each first retained cell must not exceed that coordinate's exact cut. -/
theorem exists_mem_retained_rectangle {α β : Type*} [LinearOrder α] [LinearOrder β]
    {m n : ℕ} {a : Fin (m + 2) → α} {b : Fin (n + 2) → β} (ha : Monotone a) (hb : Monotone b)
    (first : Fin (m + 1)) (second : Fin (n + 1)) {x u : α} {y v : β}
    (haCut : a first.castSucc ≤ u) (hbCut : b second.castSucc ≤ v)
    (hx : x ∈ Set.Icc (a 0) (a (Fin.last (m + 1))))
    (hy : y ∈ Set.Icc (b 0) (b (Fin.last (n + 1)))) (hout : u ≤ x ∨ v ≤ y) :
    ∃ i j, (first ≤ i ∨ second ≤ j) ∧ x ∈ Set.Icc (a i.castSucc) (a i.succ) ∧
      y ∈ Set.Icc (b j.castSucc) (b j.succ) := by
  rcases hout with hxOut | hyOut
  · obtain ⟨i, hret, hi⟩ := exists_mem_adjacent_suffix ha first ⟨haCut.trans hxOut, hx.2⟩
    obtain ⟨j, hj⟩ := hb.exists_mem_Icc_adjacent hy
    exact ⟨i, j, Or.inl hret, hi, hj⟩
  · obtain ⟨j, hret, hj⟩ := exists_mem_adjacent_suffix hb second ⟨hbCut.trans hyOut, hy.2⟩
    obtain ⟨i, hi⟩ := ha.exists_mem_Icc_adjacent hx
    exact ⟨i, j, Or.inr hret, hi, hj⟩

/-- For the first upper knot strictly beyond the switch, its lower knot is not beyond it.
This uses failure of the comparison on earlier cells, not success on the selected cell. -/
theorem lower_le_of_no_earlier_upper_gt {α : Type*} [LinearOrder α] {n : ℕ}
    (knots : Fin (n + 2) → α) (first : Fin (n + 1)) {cut : α} (origin : knots 0 ≤ cut)
    (before : ∀ i < first, ¬cut < knots i.succ) : knots first.castSucc ≤ cut := by
  cases first using Fin.cases with
  | zero => exact origin
  | succ i => exact le_of_not_gt (before i.castSucc i.castSucc_lt_succ)

end PDE.Analysis
