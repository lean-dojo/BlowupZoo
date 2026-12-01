/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.CompensationDerivativeBounds
public import NavierStokes.Nonuniqueness.Profile.PublishedCompensation

/-!
# From compensation grid values to continuum bounds

The absolute coefficient bounds are too large to certify the published derivative
bounds of orders zero through three. Grid values retain cancellation between modes.
The variation between a grid point and every point in its cell is bounded by the next
radial frequency moment and the mixed angular frequency moment.

The final theorem applies to the full imported coefficient arrays. Its sampled-value
and grid-cover obligations are explicit: no sampled numerical value is trusted here.
-/

@[expose] public noncomputable section

namespace NavierStokes.SpectralProfile

open scoped BigOperators ContDiff

/-- Angular frequencies of the six source entries, including constant diagonal modes. -/
def compensationAngularFrequency (slot : Fin 6) (l : ℕ) : ℝ :=
  ![2 * (l : ℝ), 2 * (l : ℝ) + 2, 2 * (l : ℝ) + 1,
    2 * (l : ℝ), 2 * (l : ℝ) + 2, 2 * (l : ℝ)] slot

/-- Every angular frequency is nonnegative. -/
theorem compensationAngularFrequency_nonneg (slot : Fin 6) (l : ℕ) :
    0 ≤ compensationAngularFrequency slot l := by
  fin_cases slot <;> dsimp [compensationAngularFrequency] <;> positivity

/-- Every fixed angular slice is smooth as a one-dimensional radial function. -/
theorem CompensationCoefficients.contDiff_radial_normalizedEntry {M L : ℕ}
    (Q : CompensationCoefficients M L) (slot : Fin 6) (θ : ℝ) :
    ContDiff ℝ ∞ (fun r ↦ Q.normalizedEntry slot r θ) := by
  apply ContDiff.sum
  intro m _
  apply ContDiff.sum
  intro l _
  exact (contDiff_const.mul (contDiff_compensationRadialMode slot m)).mul contDiff_const

/-- Differentiating a finite radial expansion preserves all angular factors exactly. -/
theorem CompensationCoefficients.iteratedDeriv_normalizedEntry_eq {M L : ℕ}
    (Q : CompensationCoefficients M L) (slot : Fin 6) (k : ℕ) (t θ : ℝ) :
    iteratedDeriv k (fun s ↦ Q.normalizedEntry slot s θ) t =
      ∑ m : Fin M, ∑ l : Fin L, Q.coefficient slot m l *
        iteratedDeriv k (compensationRadialMode slot m) t *
          compensationAngularMode slot l θ := by
  have hs (m : Fin M) (l : Fin L) : ContDiff ℝ ∞ (fun s ↦
      Q.coefficient slot m l * compensationRadialMode slot m s *
        compensationAngularMode slot l θ) :=
    (contDiff_const.mul (contDiff_compensationRadialMode slot m)).mul contDiff_const
  unfold normalizedEntry
  rw [iteratedDeriv_fun_sum (fun m _ ↦
    (contDiff_infty.mp (ContDiff.sum fun l _ ↦ hs m l) k).contDiffAt)]
  apply Finset.sum_congr rfl
  intro m _
  rw [iteratedDeriv_fun_sum (fun l _ ↦ (contDiff_infty.mp (hs m l) k).contDiffAt)]
  simp only [iteratedDeriv_mul_const_field, iteratedDeriv_const_mul_field]

end NavierStokes.SpectralProfile
