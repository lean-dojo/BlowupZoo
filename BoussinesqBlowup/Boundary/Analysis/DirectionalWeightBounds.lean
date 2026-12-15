module

public import BoussinesqBlowup.Boundary.Interfaces.Velocity
public import BoussinesqBlowup.Boundary.Analysis.HolderGap
import BoussinesqBlowup.Boundary.Analysis.InitialData
import BoussinesqBlowup.Boundary.FiniteRank.Bounds

/-!
# Recovering the axis and gap norms from directional bounds

## Motivation
Which terms of the energy already follow from directional estimates on the upper half-plane?

## The idea
Use the coordinate corner between the two points for the gap norm and the point on the axis
at the same height for the axis norm.

## Main results
* `weightedHolder_lt_top_of_directional` (all): both coordinate bounds control the gap norm.
* `weightedNorm_axisWeight_le_of_directional` (all): one bound controls the axis norm for odd data.

## Relations
Uses `HolderSpace.weightedSeminorm_le_of_directional` and `IsTangentiallyOdd.apply_eq_zero`.

## What stays open
These estimates do not bound either directional seminorm from a sup norm.
-/

public section

open Set Filter Asymptotics IncompressibleFlow PDE PDE.Common HolderSpace
open scoped Topology ENNReal NNReal

namespace Boussinesq.BoundaryBlowup

/-- A rectangular path in the quadrant converts the two directional bounds on the upper
half-plane into finiteness of the gap-weighted seminorm. -/
theorem weightedHolder_lt_top_of_directional {f : ℝ^2 → ℝ} {i : Fin 3} (M : Fin 2 → ℝ)
    (hM : ∀ j, directionalSeminorm j (1 / 2) upperHalfPlane (fun x ↦ f x * holderWeight i x) ≤
      ENNReal.ofReal (M j)) : weightedHolder i f < ⊤ := by
  have h₀ (h : ℝ^2) : ENNReal.ofReal (holderGap i h) * ‖h 0‖ₑ ^ ((1 / 2 : ℝ≥0) : ℝ) ≤
      ENNReal.ofReal 1 := by
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by positivity),
      ← ENNReal.ofReal_mul (holderGap_nonneg i h)]
    apply ENNReal.ofReal_le_ofReal
    simpa [holderGap, Real.sqrt_eq_rpow] using
      anisotropicWeight_mul_sqrt_le_one (holderGapCoeff_pos i) h
  have h₁ (h : ℝ^2) : ENNReal.ofReal (holderGap i h) * ‖h 1‖ₑ ^ ((1 / 2 : ℝ≥0) : ℝ) ≤
      ENNReal.ofReal (holderGap i (EuclideanSpace.single 1 1)) := by
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by positivity),
      ← ENNReal.ofReal_mul (holderGap_nonneg i h)]
    apply ENNReal.ofReal_le_ofReal
    simpa [holderGap, Real.sqrt_eq_rpow] using
      anisotropicWeight_mul_sqrt_le (holderGapCoeff_pos i) h
  have hsub : quadrant ⊆ upperHalfPlane := fun _ hx ↦ hx.2
  refine lt_of_le_of_lt (weightedSeminorm_le_of_directional (D := quadrant)
    (fun x hx z hz ↦ ⟨by simpa using hz.1, by simpa using hx.2⟩) h₀ h₁) ?_
  exact ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (((directionalSeminorm_mono hsub).trans (hM 0)).trans_lt ENNReal.ofReal_lt_top),
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (((directionalSeminorm_mono hsub).trans (hM 1)).trans_lt ENNReal.ofReal_lt_top)⟩

/-- For a tangentially odd source the horizontal directional bound pays the entire axis
weight: the weighted function vanishes at the foot of the horizontal segment. -/
theorem weightedNorm_axisWeight_le_of_directional {f : ℝ^2 → ℝ} (hf : IsTangentiallyOdd f) {M : ℝ}
    (hM : directionalSeminorm 0 (1 / 2) upperHalfPlane (fun x ↦ f x * holderWeight 0 x) ≤
      ENNReal.ofReal M) : weightedNorm f axisWeight ≤ ENNReal.ofReal M := by
  refine weightedNorm_le_iff.2 fun x hx ↦ ?_
  let z := !₂[(0 : ℝ), x 1]
  have hz : z ∈ upperHalfPlane := by change 0 < z 1; simpa [z] using hx.2
  have hzero : f z = 0 := hf.apply_eq_zero (by simp [z]) (le_of_lt hz)
  have h := directionalSeminorm_le_iff.mp hM x hx.2 z hz
    (by intro j hj; fin_cases j <;> simp_all [z])
  simp only [hzero, zero_mul, edist_zero_right] at h
  have hcoord : z 0 = 0 := by simp [z]
  rw [hcoord, edist_zero_right] at h
  rw [axisWeight, ← mul_assoc, eNorm_mul, Real.eNorm_eq_ofReal_abs (|x 0| ^ _),
    abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), Real.rpow_neg (abs_nonneg _),
    ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos (abs_pos.2 hx.1.ne') _), ← div_eq_mul_inv]
  rw [ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (abs_pos.2 hx.1.ne') _)).ne'
    ENNReal.ofReal_ne_top]
  change ‖f x * holderWeight 0 x‖ₑ ≤ ENNReal.ofReal M * ‖x 0‖ₑ ^ (1 / 2 : ℝ) at h
  rwa [Real.eNorm_eq_ofReal_abs (x 0), ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _)
    (by norm_num)] at h

end Boussinesq.BoundaryBlowup
