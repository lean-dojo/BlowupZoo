module

public import BoussinesqBlowup.Boundary.Stability.PoissonErrorSplit
public import BoussinesqBlowup.Boundary.Interfaces.PoissonErrorCertificates
import BoussinesqBlowup.Boundary.Analysis.EnergyControl
import BoussinesqBlowup.Boundary.Analysis.EnergyContinuity
import BoussinesqBlowup.Boundary.Analysis.InitialData
import BoussinesqBlowup.Boundary.Analysis.WeightPowerBounds
import BoussinesqBlowup.Boundary.Blowup.EnergyBound
import BoussinesqBlowup.Boundary.FiniteRank.PureEnergy
import PDE.Analysis.Calculus.Taylor.HalfDisc
import BoussinesqBlowup.Boundary.Analysis.DirectionalWeightBounds

/-!
# The corrected profile Poisson error has finite energy

## Motivation
Does the stored finite-energy kernel formula apply to the source of the localized velocity rows?

## The idea
Integrate the quadratic bound on the horizontal derivative from the axis. This controls the
most singular sup weight. At positive radius use the elliptic error budget, at large radius
the profile decay, and for the axis and gap terms the two directional Hölder budgets.

## Main results
* `FrozenProfile.Spec.energy₃_poissonErrorRemainder_lt_top` (family): the corrected frozen error
  has finite energy from the profile and the error norms alone.

## Relations
Uses `FrozenProfile.Spec.vanishesToOrder_partialDerivWithin_poissonErrorRemainder` and supplies
the domain of `VelocityCertificates.functional_eq` for the localized rows of (5.95).

## What stays open
The separately evolved mode errors have different jet and decay hypotheses.
-/

public section

open Set Filter Asymptotics IncompressibleFlow PDE PDE.Common HolderSpace
open scoped Topology ENNReal NNReal

namespace Boussinesq.BoundaryBlowup

/-- The corrected error is bounded near zero by a constant times the horizontal coordinate
times the squared radius. Integrate its horizontal derivative from the axis, where oddness
makes the integration constant zero. -/
theorem FrozenProfile.Spec.exists_axis_cubic_poissonErrorRemainder {P : FrozenProfile}
    (hP : P.Spec) : ∃ r > 0, ∃ A ≥ 0, ∀ x ∈ quadrant, ‖x‖ < r →
      |P.poissonErrorRemainder x| ≤ A * x 0 * ‖x‖ ^ 2 := by
  obtain ⟨A, hA, h⟩ := isBigO_iff'.mp hP.vanishesToOrder_partialDerivWithin_poissonErrorRemainder
  rw [eventually_nhdsWithin_iff] at h
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨r, hr, A, hA.le, fun x hx hxr ↦ ?_⟩
  have key := PDE.Analysis.abs_le_mul_abs_pow_mul_pow_of_partialDeriv_zero_le
    (g := P.poissonErrorRemainder) (a := 0) (m := 2) hA.le
    (fun y hy _ ↦ (hP.contDiffOn_poissonErrorRemainder.differentiableOn (by norm_num) y hy.le
      ).differentiableAt (FrozenProfile.closedUpperHalfPlane_mem_nhds_of_mem hy))
    (fun y hy hy1 _ ↦ hP.isTangentiallyOdd_poissonErrorRemainder.apply_eq_zero hy hy1.le)
    (fun y hy hyr ↦ ?_) hx.2 hxr
  · simpa [abs_of_pos hx.1] using key
  · have b := h (by simpa using hyr : dist y 0 < r) hy.le
    rw [PDE.partialDerivWithin_of_mem_nhds 0
      (FrozenProfile.closedUpperHalfPlane_mem_nhds_of_mem hy)] at b
    simpa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖y‖)] using b

/-- Off a disk of positive radius the elliptic weight controls the first decay weight,
uniformly in angle: only the most singular radial power differs. -/
theorem decayWeight_zero_le_mul_elliptic_of_radius {r : ℝ} (hr : 0 < r) {x : ℝ^2}
    (hx : r ≤ ‖x‖) : decayWeight 0 x ≤ max 1 (r ^ (-(2 / 5) : ℝ)) * ellipticWeight x := by
  have hp := hr.trans_le hx
  have hc : 1 ≤ max 1 (r ^ (-(2 / 5) : ℝ)) := le_max_left ..
  have hratio := (Real.rpow_le_rpow_of_nonpos hr hx (by norm_num : -(2 / 5 : ℝ) ≤ 0)).trans
    (le_max_right 1 _)
  have hsplit : ‖x‖ ^ (-(12 / 5) : ℝ) = ‖x‖ ^ (-(2 / 5) : ℝ) * ‖x‖ ^ (-2 : ℝ) := by
    rw [← Real.rpow_add hp]; norm_num
  rw [decayWeight_zero_expand, hsplit, ellipticWeight]
  set M := max 1 (r ^ (-(2 / 5) : ℝ))
  have hrest : 0 ≤ |x 0| ^ (-(1 / 2) : ℝ) * (3 / 5 * ‖x‖ ^ (-(1 / 2) : ℝ)) +
      3 / 10 * ‖x‖ ^ (-(1 / 6) : ℝ) := by positivity
  nlinarith only [mul_le_mul_of_nonneg_right hratio
      (show 0 ≤ |x 0| ^ (-(1 / 2) : ℝ) * ‖x‖ ^ (-2 : ℝ) by positivity),
    le_mul_of_one_le_left hrest hc]

/-- The corrected error has finite decay norm. Use axial cubic vanishing inside a disk
and the certified elliptic norm on its complement. -/
theorem FrozenProfile.Spec.weightedNorm_decay_poissonErrorRemainder_lt_top {P : FrozenProfile}
    (hP : P.Spec) {A : VelocityApproximation} {b : ResidualBudget}
    (hb : ResidualCertificates P A b) :
    weightedNorm P.poissonErrorRemainder (decayWeight 0) < ⊤ := by
  obtain ⟨r, hr, C, hC, hnear⟩ := hP.exists_axis_cubic_poissonErrorRemainder
  obtain ⟨B, hB, hρ⟩ := exists_decayWeight_le 0 hr.le
  apply lt_of_le_of_lt (b := ENNReal.ofReal (max (C * (B * (1 + r ^ (1 / 2 : ℝ))))
    (max b.poissonNorm 0 * max 1 (r ^ (-(2 / 5) : ℝ))))) _ ENNReal.ofReal_lt_top
  apply supNormOn_le_ofReal
  intro x hx
  by_cases hxr : ‖x‖ < r
  · apply le_max_of_le_left
    rw [abs_mul]
    calc _ ≤ (C * x 0 * ‖x‖ ^ 2) * |decayWeight 0 x| := by gcongr; exact hnear x hx hxr
         _ = C * (x 0 * ‖x‖ ^ 2 * |decayWeight 0 x|) := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_left (mul_abs_le_of_abs_le hB hx hxr.le
                   (hρ x (ne_zero_of_mem_quadrant hx) hxr.le)) hC
  · apply le_max_of_le_right
    have he := (enorm_le_weightedNorm (f := P.poissonErrorRemainder) (ρ := ellipticWeight)
      hx).trans hb.poissonNorm
    have he' := (ENNReal.ofReal_le_ofReal_iff (le_max_right b.poissonNorm 0)).mp
      (by simpa only [← Real.eNorm_eq_ofReal_abs] using
          he.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)) :
        ENNReal.ofReal |P.poissonErrorRemainder x * ellipticWeight x| ≤
          ENNReal.ofReal (max b.poissonNorm 0))
    rw [abs_mul, abs_of_nonneg (show 0 ≤ ellipticWeight x by
      unfold ellipticWeight; positivity)] at he'
    rw [abs_mul, abs_of_pos (decayWeight_pos 0 hx)]
    calc _ ≤ |P.poissonErrorRemainder x| * (max 1 (r ^ (-(2 / 5) : ℝ)) * ellipticWeight x) :=
               mul_le_mul_of_nonneg_left (decayWeight_zero_le_mul_elliptic_of_radius hr
                 (le_of_not_gt hxr)) (abs_nonneg _)
         _ = _ := mul_left_comm _ _ _ |>.trans (mul_comm _ _)
         _ ≤ _ := mul_le_mul_of_nonneg_right he' (zero_le_one.trans (le_max_left ..))

/-- The additional growing-weight term is bounded by the decay of the profile error,
since its far-field exponent plus the growth exponent is negative. -/
theorem FrozenProfile.Spec.weightedNorm_grow_poissonErrorRemainder_lt_top {P : FrozenProfile}
    (hP : P.Spec) {A : VelocityApproximation} {b : ResidualBudget}
    (hb : ResidualCertificates P A b) :
    weightedNorm P.poissonErrorRemainder (growWeight 0) < ⊤ := by
  obtain ⟨C, hC⟩ := hP.abs_poissonErrorRemainder_le
  refine lt_of_le_of_lt (b := weightedNorm P.poissonErrorRemainder (decayWeight 0) +
    ENNReal.ofReal (max C 0)) (weightedNorm_le_iff.2 fun x hx ↦ ?_)
    (ENNReal.add_lt_top.2 ⟨hP.weightedNorm_decay_poissonErrorRemainder_lt_top hb,
      ENNReal.ofReal_lt_top⟩)
  rw [growWeight_zero_eq, mul_add]
  refine (eNorm_add_le _ _).trans (add_le_add (enorm_le_weightedNorm hx) ?_)
  rw [Real.eNorm_eq_ofReal_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  apply ENNReal.ofReal_le_ofReal
  have hbase : 1 ≤ 1 + ‖x‖ := by linarith [norm_nonneg x]
  calc _ ≤ (max C 0 * (1 + ‖x‖) ^ P.farFieldExponent) * (1 + ‖x‖) ^ (1 / 16 : ℝ) := by
             apply mul_le_mul _ (Real.rpow_le_rpow (norm_nonneg _) (by linarith) (by norm_num))
               (Real.rpow_nonneg (norm_nonneg _) _) (by positivity)
             exact (hC x hx.2).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity))
       _ ≤ _ := by rw [mul_assoc, ← Real.rpow_add (by positivity : 0 < 1 + ‖x‖)];
                   exact mul_le_of_le_one_right (le_max_right ..)
                     (Real.rpow_le_one_of_one_le_of_nonpos hbase
                       (by linarith [hP.farFieldExponent_mem.2]))

/-- The actual corrected frozen error belongs to the finite-energy identification class
of the velocity functionals. The elliptic sup and the two directional error bounds suffice;
no velocity-remainder estimate is used. -/
theorem FrozenProfile.Spec.energy₃_poissonErrorRemainder_lt_top {P : FrozenProfile}
    (hP : P.Spec) {A : VelocityApproximation} {v : VelocityBudget A} {e : PoissonErrorBudget v}
    {b : ResidualBudget}
    (hb : ResidualCertificates P A b) (he : PoissonErrorCertificates P A v e) :
    energy₃ ⟨P.poissonErrorRemainder, 0, 0⟩ < ⊤ := by
  have haxis := (weightedNorm_axisWeight_le_of_directional
    hP.isTangentiallyOdd_poissonErrorRemainder
    (he.holder 0)).trans_lt ENNReal.ofReal_lt_top
  have hholder := weightedHolder_lt_top_of_directional e.holder he.holder
  have hdec := hP.weightedNorm_decay_poissonErrorRemainder_lt_top hb
  have hgrow := hP.weightedNorm_grow_poissonErrorRemainder_lt_top hb
  exact (pureVorticity_energy₃_lt_top_iff _).2 ⟨hdec, hholder, haxis, hgrow⟩

end Boussinesq.BoundaryBlowup
