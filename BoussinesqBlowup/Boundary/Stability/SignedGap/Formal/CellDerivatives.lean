module

public import Upstream.PDEAtlas.Analysis.Calculus.Deriv.SignedSegment
public import BoussinesqBlowup.Boundary.Stability.SignedGap.Formal.CellBin

/-!
# Movement across two adjacent cells in the signed gap estimate

## Motivation
Which physical velocity derivatives control the movement term of (D.16) on one cell pair?

## The idea
Follow each coordinate path from the same initial point to the same final point.
The signed partial derivative on a leg gives its signed increment, even if the leg crosses
a mesh seam. Sum four prices per path, then take the smaller total.

## Main results
* `FrozenProfile.holderGapRate_le_of_cell_derivatives` (all): the moving weight on an ordered
  pair from signed partials of the same full velocity.

## Relations
`PDE.signed_coordinate_sub_le` supplies the leg bounds of
`FrozenProfile.holderGapRate_le_of_two_paths`.

## What stays open
The physical enclosures on both visited cells, damping, forcing, and the strict margin.
-/

public section

open PDE Set

namespace Boussinesq.BoundaryBlowup.FrozenProfile

/-- Bound the movement of the gap on an ordered pair from one-sided derivative prices
of the physical velocity along its two paths. Each seam is shared by the two velocity
outputs; their mean value points need not agree. -/
theorem holderGapRate_le_of_cell_derivatives (P : FrozenProfile) (j : Fin 3)
    (U : ℝ^2 → ℝ^2) {x z : ℝ^2} (hne : x ≠ z) (forward : Fin 2 → Bool)
    (seam : Bool → Fin 2 → ℝ) (price : Bool → Fin 2 → Fin 2 → Bool → ℝ) :
    let h := x - z
    let sign := fun i ↦ if forward i then (1 : ℝ) else -1
    let kx := holderGapRateModulus j h !₂[(1 : ℝ), 0]
    let ky := holderGapRateModulus j h !₂[(0 : ℝ), 1]
    let weight := fun (i : Fin 2) ↦ -(if i = 0 then kx else ky) * sign i
    let field := fun (i : Fin 2) (y : ℝ^2) ↦ (P.numericalVelocity y + U y) i
    let corner := fun route : Bool ↦ if route then !₂[z 0, x 1] else !₂[x 0, z 1]
    let start := fun route (k : Fin 2) ↦ if (k == 0) == route then corner route else z
    let atTime := fun route k (t : ℝ) ↦
      coordinateLine k (start route k) (start route k k + t * h k)
    let cap := fun route i k ↦ seam route k * price route i k true +
      (1 - seam route k) * price route i k false
    let total := fun route ↦ cap route 0 0 + cap route 0 1 + cap route 1 0 + cap route 1 1
    (∀ i, 0 ≤ sign i * h i) → (∀ route k, seam route k ∈ Icc 0 1) →
    (∀ route i k, ContinuousOn (field i ∘ atTime route k) (Icc 0 1)) →
    (∀ route i k (side : Bool) t,
      t ∈ (if side then Ioo 0 (seam route k) else Ioo (seam route k) 1) →
      DifferentiableAt ℝ (field i) (atTime route k t) ∧
      weight i * ((∂[k] (field i)) (atTime route k t) * h k) ≤ price route i k side) →
    holderGapRate j h (P.numericalTransport x + U x - (P.numericalTransport z + U z)) ≤
      -(P.spatialRate / 2) + min (total true) (total false) := by
  intro h sign kx ky weight field corner start atTime cap total hor hs hc hd
  let stop := fun route (k : Fin 2) ↦ if (k == 0) == route then x else corner route
  apply P.holderGapRate_le_of_two_paths j U hne forward cap hor
  intro route i k
  have disp : stop route k k - start route k k = h k := by
    cases route <;> fin_cases k <;> rfl
  have ends : coordinateLine k (start route k) (stop route k k) = stop route k := by
    ext axis
    cases route <;> fin_cases k <;> fin_cases axis <;> simp [start, stop, corner, coordinateLine]
  have leg := signed_coordinate_sub_le (field i) k (start route k) (stop route k k)
    (weight i) (seam route k) (price route i k) (hs route k)
  dsimp only at leg
  rw [disp, ends] at leg
  have bound := leg (hc route i k) (hd route i k)
  by_cases last : ((k == 0) == route) = true <;>
    simpa only [start, stop, last, ite_true, Bool.false_eq_true, ite_false, field,
      PiLp.sub_apply, weight, cap] using bound

end Boussinesq.BoundaryBlowup.FrozenProfile
