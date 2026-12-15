module

public import BoussinesqBlowup.Boundary.Stability.SignedGap.Formal.CellBin
import BoussinesqBlowup.Boundary.Analysis.EnergyBootstrap

/-!
# Two paths and an optional endpoint price

## Motivation
How is the forcing increment priced when the raw lower displacement of the pair is zero?

## The idea
Normalize the displacement before pricing either rectangular path. The gap then cancels
the square roots of the leg lengths. A finite raw endpoint price is an independent candidate.

## Main results
* `holderGap_increment_le_of_two_paths` (all): the smaller of the two normalized path prices.
* `holderRemainder_le_of_endpoint_prices` (all): the raw endpoint price away from zero.

## Relations
Uses `anisotropicWeight_sqrt_price_le_bin` and `FrozenProfile.signedHolderRow_of_jointBin`.

## What stays open
The enclosures of the actual forcing legs and the corresponding signed margin are not proved.
-/

@[expose] public noncomputable section

namespace Boussinesq.BoundaryBlowup

/-- Two rectangular paths price the same scalar increment. The normalized lower corner
is nonzero even when the two mesh rectangles themselves touch. -/
theorem holderGap_increment_le_of_two_paths (j : Fin 3) (field : ℝ^2 → ℝ)
    {x z direction lower upper : ℝ^2} {scale energy : ℝ} (hs : 0 < scale) (hE : 0 < energy)
    (hd : x - z = scale • direction) (hne : lower ≠ 0) (hl : ∀ i, |lower i| ≤ |direction i|)
    (hu : ∀ i, |direction i| ≤ |upper i|) (horizontal vertical : Bool → ℝ)
    (hh : ∀ side, 0 ≤ horizontal side) (hv : ∀ side, 0 ≤ vertical side) :
    let corner := fun side : Bool ↦ if side then !₂[z 0, x 1] else !₂[x 0, z 1]
    let horizontalLeg := fun side ↦
      if side then field x - field (corner side) else field (corner side) - field z
    let verticalLeg := fun side ↦
      if side then field (corner side) - field z else field x - field (corner side)
    let price := fun side ↦ horizontal side * √|upper 0| + vertical side * √|upper 1|
    (∀ side, |horizontalLeg side| ≤ energy * (horizontal side * √|(x - z) 0|)) →
    (∀ side, |verticalLeg side| ≤ energy * (vertical side * √|(x - z) 1|)) →
    holderGap j (x - z) * |field x - field z| / energy ≤
      holderGap j lower * min (price true) (price false) := by
  intro corner horizontalLeg verticalLeg price hH hV
  have path (side : Bool) : holderGap j (x - z) * |field x - field z| / energy ≤
      holderGap j lower * price side := by
    have split : field x - field z = horizontalLeg side + verticalLeg side := by
      cases side <;> dsimp [horizontalLeg, verticalLeg] <;> ring
    have legs := (abs_add_le (horizontalLeg side) (verticalLeg side)).trans
      (add_le_add (hH side) (hV side))
    rw [← split, ← mul_add] at legs
    have bin : holderGap j (x - z) *
        (horizontal side * √|(x - z) 0| + vertical side * √|(x - z) 1|) ≤
        holderGap j lower * price side := by
      rw [hd]
      exact anisotropicWeight_sqrt_price_le_bin (holderGapCoeff_pos j) hs (hh side) (hv side)
        hne hl hu
    calc _ ≤ holderGap j (x - z) *
            (energy * (horizontal side * √|(x - z) 0| + vertical side * √|(x - z) 1|)) / energy :=
              div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left legs (holderGap_nonneg j _)) hE.le
         _ = holderGap j (x - z) *
            (horizontal side * √|(x - z) 0| + vertical side * √|(x - z) 1|) := by field_simp
         _ ≤ _ := bin
  rcases le_total (price true) (price false) with h | h
  · simpa only [min_eq_left h] using path true
  · simpa only [min_eq_right h] using path false

/-- At a nonzero lower displacement the cost of the physical remainder difference is
bounded by the two raw decay prices, each reweighted at its own endpoint. -/
theorem holderRemainder_le_of_endpoint_prices (j : Fin 3) (U : ℝ^2 → ℝ^2)
    (W : PerturbationState) (R : ℝ^2 → ℝ) {x z lower : ℝ^2} (hx : x ∈ quadrant)
    (hz : z ∈ quadrant) (hne : lower ≠ 0) (hl : ∀ i, |lower i| ≤ |(x - z) i|)
    {energy : ℝ} (hE : 0 < energy) (raw ratio : ℝ^2 → ℝ) :
    let T := holderWeightTransport j U
    let w := holderWeight j
    let state := fun y ↦ W.component j y * w y
    (∀ y ∈ ({x, z} : Set (ℝ^2)), |T y * W.component j y + R y| * decayWeight j y ≤
      energy * raw y) →
    (∀ y ∈ ({x, z} : Set (ℝ^2)), w y / decayWeight j y ≤ ratio y) →
    (holderScale j : ℝ) * |(T x * state x - T z * state z + (R x * w x - R z * w z)) *
      holderGap j (x - z)| / energy ≤
      holderScale j * (raw x * ratio x + raw z * ratio z) * holderGap j lower := by
  intro T w state hraw hratio
  let H := fun y ↦ T y * W.component j y + R y
  have price {y : ℝ^2} (hy : y ∈ quadrant) (hmem : y ∈ ({x, z} : Set (ℝ^2))) :
      |H y * w y| ≤ energy * (raw y * ratio y) := by
    have hφ := decayWeight_pos j hy
    have hψ := holderWeight_pos j (ne_zero_of_mem_quadrant hy)
    have hb := hraw y hmem
    have hprod := (mul_nonneg (abs_nonneg _) hφ.le).trans hb
    rw [abs_mul, abs_of_pos hψ]
    calc |H y| * w y = (|H y| * decayWeight j y) * (w y / decayWeight j y) := by field_simp
         _ ≤ (energy * raw y) * ratio y := mul_le_mul hb (hratio y hmem)
           (div_nonneg hψ.le hφ.le) hprod
         _ = _ := by ring
  have hp := add_le_add (price hx (by simp)) (price hz (by simp))
  have hheight := (abs_sub _ _).trans hp
  have heq : T x * state x - T z * state z + (R x * w x - R z * w z) = H x * w x - H z * w z := by
    dsimp [H, state]; ring
  have hgap : holderGap j (x - z) ≤ holderGap j lower :=
    anisotropicWeight_le_of_abs_le (holderGapCoeff_pos j) hne hl
  rw [heq, div_le_iff₀ hE, abs_mul, abs_of_nonneg (holderGap_nonneg j _)]
  have hbound := mul_le_mul hheight hgap (holderGap_nonneg j _) ((abs_nonneg _).trans hheight)
  exact (mul_le_mul_of_nonneg_left hbound (holderScale_nonneg j)).trans_eq (by ring)

end Boussinesq.BoundaryBlowup
