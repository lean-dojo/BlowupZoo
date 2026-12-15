module

public import BoussinesqBlowup.Boundary.Stability.SignedGap.Formal.Transverse

/-!
# A one-sided Jacobian endpoint on a normalized displacement chart

## Motivation
Which Jacobian endpoint pays for a signed derivative charge on the physical leg?

## The idea
Cancel the positive length scale from the logarithmic gap modulus against the coordinate
displacement. Orient the Jacobian by the relative sign of the two coordinates. Its
multiplier is nonpositive, so only a lower endpoint of this oriented Jacobian is needed.

## Main results
* `signedGapCharge_le_of_chart_endpoint` (all): a signed derivative price on a normalized bin.

## Relations
Uses `signedGapChartProduct` and `holderGapRateModulus_mul_norm_smul`; the result supplies
the one-sided prices in `FrozenProfile.holderGapRate_le_of_cell_derivatives`.

## What stays open
The archived endpoint must bound the physical partial on each visited cell.
-/

public section

namespace Boussinesq.BoundaryBlowup

/-- An upper leg charge uses only a lower bound for the signed Jacobian. For opposite
coordinate signs this means an upper bound for the original Jacobian, with no dummy
endpoint from the tables. -/
theorem signedGapCharge_le_of_chart_endpoint (j : Fin 3) (k : Fin 2)
    (lo u hi direction : ℝ^2) {s orient jac bound : ℝ} (same : Bool) (hs : 0 < s)
    (hlo : lo ≠ 0) (hu : u ≠ 0) (hl : ∀ i, |lo i| ≤ |u i|) (hh : ∀ i, |u i| ≤ |hi i|)
    (hor : orient * u k = if same then |u k| else -|u k|)
    (hj : bound ≤ if same then jac else -jac) :
    let mod := fun h ↦ holderGapRateModulus j h direction;
    -(mod (s • u)) * orient * (jac * (s • u) k) ≤
      max (bound * -(mod lo * |hi k|)) (bound * -(mod hi * |lo k|)) := by
  intro mod
  have cancel : mod (s • u) * s = mod u := by
    apply mul_right_cancel₀ (norm_ne_zero_iff.mpr hu)
    simpa only [mod, norm_smul, Real.norm_eq_abs, abs_of_pos hs, mul_assoc] using
      holderGapRateModulus_mul_norm_smul j u direction hs
  have endpoints := (signedGapChartProduct j k lo u hi direction hlo hu hl hh hj le_rfl).2
  change (if same then jac else -jac) * -(mod u * |u k|) ≤ _ at endpoints
  calc _ = -((mod (s • u) * s) * (orient * u k) * jac) := by
             simp only [PiLp.smul_apply, smul_eq_mul]; ring
       _ = (if same then jac else -jac) * -(mod u * |u k|) := by
             rw [cancel, hor]; cases same <;> simp <;> ring
       _ ≤ _ := endpoints

end Boussinesq.BoundaryBlowup
