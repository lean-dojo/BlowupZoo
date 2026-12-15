module

public import PDE.Analysis.Approximation.UniformGrid

/-!
# Covering an outer collar with one center bin

## Motivation
Which edge and corner cells can contain a source outside a translating coordinate column?

## The idea
Choose the bins for the center coordinates once. They bound both signed tails of every
source offset. An offset in the central transverse interval belongs to some unit cell.

## Main results
* `exists_common_ring_enclosure` (all): cover each active strip, including corner rectangles.

## Relations
Uses `Approximation.exists_uniform_unit_cell` for both subdivisions.

## What stays open
The closed edge cells can overlap, and the cover assigns no costs to them.
-/

public noncomputable section

open Set
namespace PDE.Analysis

/-- One choice of center bin works for every source and every active axis.
The transverse coordinate falls in a signed tail or one of the central unit intervals. -/
theorem exists_common_ring_enclosure {ι : Type*} {m k : ℕ} (hm : 0 < m) (hk : 0 < k)
    (width center : ι → ℝ) (hw : ∀ i, 0 < width i) (hx : ∀ i, center i ∈ Icc 0 (width i)) :
    ∃ b : ι → Fin m,
      let L := fun i ↦ ((((b i : ℕ) : ℝ) + 1) / m) * width i
      let U := fun i ↦ (1 - ((b i : ℕ) : ℝ) / m) * width i
      let tail := fun i (s : ℝ) ↦ s ∈ Icc (-(k : ℝ) - L i) (-k) ∨ s ∈ Icc (k : ℝ) (k + U i)
      ∀ (y : ι → ℝ), (∀ i, y i ∈ Icc (-(k : ℝ)) (k + width i)) →
        ∀ ax, (k : ℝ) < |y ax - center ax| → ∀ i,
          tail ax (y ax - center ax) ∧ (tail i (y i - center i) ∨ ∃ j : Fin (2*k),
            y i - center i ∈ Icc (-(k : ℝ) + j) (-(k : ℝ) + j + 1)) := by
  choose b hb using fun i ↦ Approximation.exists_uniform_unit_cell m hm (x := center i / width i)
    ⟨div_nonneg (hx i).1 (hw i).le, (div_le_one (hw i)).2 (hx i).2⟩
  refine ⟨b, ?_⟩
  intro L U tail y hy
  have hbox (i) : y i - center i ∈ Icc (-(k : ℝ) - L i) (k + U i) := by
    have h₁ := (le_div_iff₀ (hw i)).mp (hb i).1
    have h₂ := (div_le_iff₀ (hw i)).mp (hb i).2
    constructor
    · dsimp [L]; linarith only [(hy i).1, h₂]
    · dsimp [U]; rw [sub_mul, one_mul]; linarith only [(hy i).2, h₁]
  have hout (i) (hi : (k : ℝ) < |y i - center i|) : tail i (y i - center i) := by
    rcases lt_abs.mp hi with hp | hn
    · exact Or.inr ⟨hp.le, (hbox i).2⟩
    · exact Or.inl ⟨(hbox i).1, by linarith only [hn]⟩
  intro ax ha i
  refine ⟨hout ax ha, ?_⟩
  by_cases ho : (k : ℝ) < |y i - center i|
  · exact Or.inl (hout i ho)
  right
  have hr := abs_le.mp (not_lt.mp ho)
  have hpos : (0 : ℝ) < 2 * k := by positivity
  obtain ⟨j, hj⟩ := Approximation.exists_uniform_unit_cell (2*k) (by omega)
    (x := (y i - center i + k) / (2*k)) ⟨div_nonneg (by linarith only [hr.1]) hpos.le,
      (div_le_one hpos).2 (by linarith only [hr.2])⟩
  push_cast at hj
  refine ⟨j, ?_, ?_⟩
  · have := (div_le_div_iff_of_pos_right hpos).mp hj.1; linarith
  · have := (div_le_div_iff_of_pos_right hpos).mp hj.2; linarith

end PDE.Analysis
