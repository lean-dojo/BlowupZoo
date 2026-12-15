module

public import PDE.Analysis.Approximation.FiniteSubdivision
public import PDE.Analysis.InnerProductSpace.Euclidean.Coordinates

/-!
# Two displacement charts on a planar mesh

## Motivation
Which bin contains a nonzero displacement with arbitrary coordinate signs?

## The idea
Divide by the larger absolute coordinate. In the remaining coordinate apply the adjacent-knot
cover of the closed unit interval.

## Main results
* `exists_direction_bin` (all): a common pair of corners encloses the normalized vector.

## Relations
Uses `Monotone.exists_mem_Icc_adjacent`; `separatedGapPrice_le_of_chart` prices these bins.

## What stays open
The knot sequence must cover the unit interval; no specific number of bins is assumed.
-/

@[expose] public noncomputable section

namespace PDE.Analysis

/-- Either displacement chart contains a normalized nonzero planar vector. The same list
of adjacent closed intervals covers ties and both coordinate axes. -/
theorem exists_displacement_chart {n : ℕ} {knots : Fin (n + 2) → ℝ} (hm : Monotone knots)
    (hfirst : knots 0 = 0) (hlast : knots (Fin.last (n + 1)) = 1) {h : ℝ^2} (hh : h ≠ 0) :
    ∃ (s : ℝ) (u : ℝ^2) (i : Fin (n + 1)), 0 < s ∧ h = s • u ∧
      ((|u 0| = 1 ∧ |u 1| ∈ Set.Icc (knots i.castSucc) (knots i.succ)) ∨
       (|u 1| = 1 ∧ |u 0| ∈ Set.Icc (knots i.castSucc) (knots i.succ))) := by
  let s := max |h 0| |h 1|
  have hle (i : Fin 2) : |h i| ≤ s := by fin_cases i <;> simp [s]
  have hs : 0 < s := by
    by_contra! hn
    apply hh
    ext i
    exact abs_nonpos_iff.mp ((hle i).trans hn)
  let u := s⁻¹ • h
  have heq : h = s • u := by simp [u, smul_smul, hs.ne']
  have hu (i : Fin 2) : |u i| = |h i| / s := by
    simp [u, PiLp.smul_apply, abs_mul, abs_of_pos hs, div_eq_inv_mul]
  have select (i : Fin 2) := hm.exists_mem_Icc_adjacent (x := |u i|)
  have inRange (i : Fin 2) : |u i| ∈ Set.Icc (knots 0) (knots (Fin.last (n + 1))) := by
    rw [hfirst, hlast]
    exact ⟨abs_nonneg _, by rw [hu, div_le_one hs]; exact hle i⟩
  rcases le_total |h 1| |h 0| with hmajor | hmajor
  · obtain ⟨i, hi⟩ := select 1 (inRange 1)
    exact ⟨s, u, i, hs, heq, Or.inl ⟨by rw [hu, ← max_eq_left hmajor, div_self hs.ne'], hi⟩⟩
  · obtain ⟨i, hi⟩ := select 0 (inRange 0)
    exact ⟨s, u, i, hs, heq, Or.inr ⟨by rw [hu, ← max_eq_right hmajor, div_self hs.ne'], hi⟩⟩

/-- The corners of a displacement bin; `true` fixes the first coordinate at one. -/
def directionCorner (chart : Bool) (node : ℝ) : ℝ^2 :=
  if chart then !₂[1, node] else !₂[node, 1]

/-- The two charts of adjacent knots enclose every signed direction after positive rescaling.
One coordinate is exactly one even at an axis or a tie. -/
theorem exists_direction_bin {n : ℕ} {knots : Fin (n + 2) → ℝ} (hm : Monotone knots)
    (hfirst : knots 0 = 0) (hlast : knots (Fin.last (n + 1)) = 1) {h : ℝ^2} (hh : h ≠ 0) :
    ∃ (idx : Bool × Fin (n + 1)) (s : ℝ) (u : ℝ^2), 0 < s ∧ h = s • u ∧
      (∀ k, |directionCorner idx.1 (knots idx.2.castSucc) k| ≤ |u k|) ∧
      (∀ k, |u k| ≤ |directionCorner idx.1 (knots idx.2.succ) k|) := by
  obtain ⟨s, u, i, hs, heq, hchart⟩ := exists_displacement_chart hm hfirst hlast hh
  have hn (k : Fin (n + 2)) : 0 ≤ knots k := hfirst ▸ hm (Fin.zero_le k)
  rcases hchart with ⟨hmajor, hminor⟩ | ⟨hmajor, hminor⟩
  · refine ⟨(true, i), s, u, hs, heq, ?_, ?_⟩ <;> intro k <;> fin_cases k <;>
      simp_all [directionCorner, abs_of_nonneg (hn _), Set.mem_Icc]
  · refine ⟨(false, i), s, u, hs, heq, ?_, ?_⟩ <;> intro k <;> fin_cases k <;>
      simp_all [directionCorner, abs_of_nonneg (hn _), Set.mem_Icc]

/-- A closed displacement bin is not excluded by the box bounds, even when a lower
box displacement vanishes. Both tests are in product form and require no division by it. -/
theorem displacement_bin_products {major minor majorLo majorHi minorLo minorHi lo hi : ℝ}
    (hm : 0 < major) (hn : 0 ≤ lo) (hmajor : major ∈ Set.Icc majorLo majorHi)
    (hminor : minor ∈ Set.Icc minorLo minorHi) (hbin : minor / major ∈ Set.Icc lo hi) :
    minorLo ≤ hi * majorHi ∧ lo * majorLo ≤ minorHi := by
  exact ⟨hminor.1.trans (((div_le_iff₀ hm).1 hbin.2).trans
    (mul_le_mul_of_nonneg_left hmajor.2 (hn.trans (hbin.1.trans hbin.2)))),
    (mul_le_mul_of_nonneg_left hmajor.1 hn).trans (((le_div_iff₀ hm).1 hbin.1).trans hminor.2)⟩

/-- The clamped separation of two equal or neighboring mesh intervals is zero. -/
theorem neighboring_lower_displacement {knots : ℕ → ℝ} (hm : Monotone knots)
    (base offset : ℕ) (hn : offset ≤ 1) : max (knots (base + offset) - knots (base + 1)) 0 = 0 :=
  max_eq_right (sub_nonpos.2 (hm (Nat.add_le_add_left hn base)))

end PDE.Analysis
