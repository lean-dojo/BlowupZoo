module

public import BoussinesqBlowup.Boundary.Stability.FiniteRadius.Formal.GradientStretch
public import BoussinesqBlowup.Boundary.Stability.NominalForcing.Formal.VerticalRange
public import BoussinesqBlowup.Boundary.Stability.NominalForcing.Formal.Products
import BoussinesqBlowup.Boundary.Analysis.EnergyBootstrap
import BoussinesqBlowup.Boundary.Analysis.StrainBound
import PDE.FDeriv.PartialDeriv.Slices

/-!
# The stretching product of an assembled range

## Motivation
Which of the three stretching estimates can be taken at the same physical observation?

## The idea
The assembled spatial field vanishes on the axis. Its horizontal derivative therefore controls
its value divided by the horizontal coordinate. Use the printed common-corner comparison to
move that coordinate to the weight and keep the independent raw and weighted estimates.

## Main results
* `abs_duhamelSum_stretch_le` (family): three prices for either weighted gradient product.

## Relations
Uses `gradientStretch_le_corner`, `abs_stretch_le_min` and the solution's axis traces.

## What stays open
The raw heights, weighted heights and ray averages at the observed time and their signed sum.
-/

public noncomputable section

namespace Boussinesq.BoundaryBlowup

open PDE PDE.Analysis.Approximation Set

/-- The three stretching prices apply to the same component of the Duhamel range. Its
axis trace is inherited from the modes; the common corner bounds the physical weight ratio. -/
theorem abs_duhamelSum_stretch_le {P : FrozenProfile} {D : FiniteRankData}
    {damping : ℝ} {b : SpaceTimeBudget D} (hb : SpaceTimeCertificates P D damping b)
    (response : D.SeparatedSolution)
    (smooth : ∀ m k j, ContDiff ℝ 3 ((response.field m k).component j))
    {a : D.Mode → ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) (hc : ∀ m, ContinuousOn (a m) (Icc 0 t))
    (component index : Fin 3) (hi : index = 1 ∨ index = 2) {point : ℝ^2} (hp : point ∈ quadrant)
    {upper xmax angle factor raw cap plain avg : ℝ} (hr : ‖point‖ ≤ upper) (hx : point 0 ≤ xmax)
    (hang : point 0 / ‖point‖ ≤ angle) {cost : ℝ → ℝ}
    (stopped : RayAverageBound cost (point 0) avg) :
    let field := (D.duhamelSum a t).component component
    (∀ s, 0 < s → |(∂[0] field) (coordinateLine 0 point s)| ≤ cost s) →
    |factor * field point| * decayWeight index point ≤ raw →
    |factor| * holderWeight 0 point ≤ cap →
    |field point| * decayWeight index point / holderWeight 0 point ≤ plain →
    |factor * field point| * decayWeight index point ≤ min raw
      (cap * min (gradientStretchCorner index upper xmax angle * avg) plain) := by
  intro field slope direct first height
  have regular : ContDiff ℝ 3 field := by
    dsimp only [field]
    rw [response.duhamelSum_component_eq ht hc component]
    exact response.contDiff_remainderField smooth a t component
  have zero : (field ∘ coordinateLine 0 point) 0 = 0 := by
    apply FiniteRankData.duhamelSum_component_eq_zero_of_forall ht component
    intro m time htime
    exact hb.solution_component_eq_zero_of_axis m component htime
      (by simp [coordinateLine]) (by simpa [coordinateLine] using hp.2.le)
  have hxabs : |point 0| = point 0 := abs_of_pos hp.1
  have valid := gradientStretch_le_corner (pt := point) (xmax := xmax) (angle := angle) index hi
    (by simpa only [hxabs] using hp.1) (norm_pos_iff.mpr (ne_zero_of_mem_quadrant hp)) hr
    (by simpa only [hxabs] using hx) (by simpa only [hxabs] using hang)
  rw [hxabs] at valid
  have self := coordinateLine_self 0 point
  simpa only [Function.comp_apply, self] using abs_stretch_le_min
    (field := field ∘ coordinateLine 0 point)
    (deriv := fun s ↦ (∂[0] field) (coordinateLine 0 point s)) hp.1 zero
    (regular.continuous.comp (contDiff_coordinateLine 0 point).continuous).continuousOn
    (fun s _ ↦ hasDerivAt_comp_coordinateLine 0 point s (regular.differentiable (by norm_num) _))
    slope stopped (decayWeight_nonneg index point) (holderWeight_pos 0 (ne_zero_of_mem_quadrant hp))
    (by simpa only [Function.comp_apply, self] using direct) first valid
    (by simpa only [Function.comp_apply, self] using height)

end Boussinesq.BoundaryBlowup
