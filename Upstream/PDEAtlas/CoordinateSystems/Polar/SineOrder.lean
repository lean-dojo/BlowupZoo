module

public import PDE.Analysis.InnerProductSpace.Euclidean.Coordinates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Ordering the polar sines along a planar rectangle

## Motivation
Which endpoint controls the polar angle on the horizontal-then-vertical path?

## The idea
In the first quadrant comparison of the normalized vertical coordinates reduces to a
cross product. Moving right decreases the angle; at fixed abscissa it increases with height.

## Main results
* `PDE.polarSine_le_iff_cross` (all): compare angles without taking an inverse tangent.
* `PDE.polarSine_le_on_elbow` (all): one endpoint upper bound covers both legs.

## Relations
The norm identity is `EuclideanSpace.real_norm_sq_eq`. The coupled coefficient and damping
test uses the upper bound on both legs and the actual angle at the damping endpoint.

## What stays open
No directional estimate for a function on a rectangle follows from the geometry alone.
-/

public section

namespace PDE

/-- Normalizing the vertical coordinates preserves their angular order. The cross product
avoids division by either coordinate and works also on the horizontal ray. -/
theorem polarSine_le_iff_cross {u v : ℝ^2} (hu : 0 < u 0) (hv : 0 < v 0)
    (huv : 0 ≤ u 1) (hvv : 0 ≤ v 1) :
    u 1 / ‖u‖ ≤ v 1 / ‖v‖ ↔ u 1 * v 0 ≤ v 1 * u 0 := by
  have norm_pos' (y : ℝ^2) (positive : 0 < y 0) : 0 < ‖y‖ :=
    positive.trans_le ((le_abs_self _).trans (EuclideanSpace.abs_apply_le_norm y 0))
  rw [div_le_div_iff₀ (norm_pos' u hu) (norm_pos' v hv),
    ← sq_le_sq₀ (mul_nonneg huv (norm_nonneg v)) (mul_nonneg hvv (norm_nonneg u)),
    ← sq_le_sq₀ (mul_nonneg huv hv.le) (mul_nonneg hvv hu.le)]
  simp only [mul_pow, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  constructor <;> intro bound <;> linarith only [bound]

/-- On the horizontal leg from `x` to `(z₀,x₁)`, or the vertical leg from there to `z`,
the normalized height never exceeds the greater endpoint value. -/
theorem polarSine_le_on_elbow {x z y : ℝ^2} (hx : 0 < x 0) (order : x 0 ≤ z 0)
    (hxy : 0 ≤ x 1) (hzy : 0 ≤ z 1)
    (leg : (x 0 ≤ y 0 ∧ y 1 = x 1) ∨ (y 0 = z 0 ∧ 0 ≤ y 1 ∧ y 1 ≤ max (x 1) (z 1))) :
    y 1 / ‖y‖ ≤ max (x 1 / ‖x‖) (z 1 / ‖z‖) := by
  obtain ⟨hy, eq⟩ | ⟨eq, nonneg, top⟩ := leg
  · apply le_max_of_le_left
    apply (polarSine_le_iff_cross (hx.trans_le hy) hx (eq ▸ hxy) hxy).2
    rw [eq]; exact mul_le_mul_of_nonneg_left hy hxy
  · have first : 0 < y 0 := eq ▸ hx.trans_le order
    rcases le_total (z 1) (x 1) with down | up
    · apply le_max_of_le_left
      apply (polarSine_le_iff_cross first hx nonneg hxy).2
      rw [max_eq_left down] at top
      rw [eq]; exact mul_le_mul top order hx.le hxy
    · apply le_max_of_le_right
      apply (polarSine_le_iff_cross first (hx.trans_le order) nonneg hzy).2
      rw [max_eq_right up] at top
      rw [eq]; exact mul_le_mul_of_nonneg_right top (hx.le.trans order)

end PDE
