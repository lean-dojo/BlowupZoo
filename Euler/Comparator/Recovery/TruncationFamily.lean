/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import Euler.Comparator.Bridge.Classical
import Euler.Comparator.Truncation.Family
import Euler.Comparator.Truncation.FamilySmooth
import Euler.Compactness.Smooth.TimeField

/-!
# Radial-potential truncation of Comparator solutions

Every solution `v` in the Clay-type class `Euler.EulerExistenceAndSmoothnessR3` has a
`Euler.ComparatorBridge.FiniteEnergyTruncationFamily`. Its member at radius `R > 0` is the
radial-potential truncation `Euler.ComparatorBridge.finiteEnergyTruncation (v · t) R` of
`Euler.Comparator.Truncation.EnergyTruncation`. It is divergence free and square integrable, it
equals `v` on the open ball of radius `R`, and its energy is at most
`Euler.ComparatorBridge.truncationEnergyConstant` times the energy bound of the class. No
integrability of the derivatives of `v` enters. The family is built in the square time `t²`,
where it is jointly smooth and supported in the ball of radius `2R`, and then pulled back by the
square root `Euler.ComparatorBridge.unitSqrtTime`. This keeps every spatial jet continuous in
time, as `SmoothTimeField` requires. `Euler.Comparator.Recovery.CompactVorticity` uses the flows
of these truncations as characteristics.

## Main definitions

* `Euler.ComparatorBridge.unitSqrtTime`: the square root as a continuous map of `[0, 1]`
* `Euler.EulerExistenceAndSmoothnessR3.finiteEnergyTruncationTimeField`: the truncation at radius
  `R` as a smooth time field on `[0, 1]`
* `Euler.EulerExistenceAndSmoothnessR3.finiteEnergyTruncationFamily`: the truncation family, with
  energy bound a fixed multiple of the energy bound of the class

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Theorem 1.1.
-/

noncomputable section


open Set MeasureTheory EulerSmoothLimit Euler.ComparatorBridge
open scoped ContDiff Topology

namespace Euler.ComparatorBridge

/-- Square-root reparametrization of the unit time interval. -/
def unitSqrtTime : C(Icc (0 : ℝ) 1, Icc (0 : ℝ) 1) where
  toFun t := ⟨Real.sqrt t, Real.sqrt_nonneg _, by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt t.property.2⟩
  continuous_toFun := (Real.continuous_sqrt.comp continuous_subtype_val).subtype_mk _

/-- The underlying real time of the square-root reparametrization is `√t`. -/
@[simp] theorem unitSqrtTime_apply (t : Icc (0 : ℝ) 1) :
    (unitSqrtTime t : ℝ) = Real.sqrt t := rfl

end Euler.ComparatorBridge

namespace Euler.EulerExistenceAndSmoothnessR3

variable {u₀ : Space → Space} {v : Space → ℝ → Space} {p : Space → ℝ → ℝ}
  (h : EulerExistenceAndSmoothnessR3 u₀ v p)

/-- The square-time parametrization is jointly smooth and uniformly supported,
so all its spatial jets form continuous bounded time paths. -/
def finiteEnergyTruncationSquareTimeField (R : ℝ) (hR : 0 < R) :
    SmoothTimeField (Icc (0 : ℝ) 1) Space Space :=
  SmoothTimeField.ofContDiffOnCompactSupport (Icc (0 : ℝ) 1)
    (fun tx : ℝ × Space ↦ finiteEnergyTruncation (fun y ↦ v y (tx.1 ^ 2)) R tx.2)
    ((potentialTruncation_square_family_smooth (Function.uncurry v) h.velocity_smooth
      (truncationCutoff R) (truncationCutoff_smooth R)).comp
        (contDiff_snd.prodMk contDiff_fst)).contDiffOn
    (Metric.closedBall 0 (2 * R)) (isCompact_closedBall _ _)
    (fun t _ht ↦ finiteEnergyTruncation_support (fun y ↦ v y (t ^ 2)) R hR)

/-- Reparametrizing by square root recovers the exact physical-time
truncation, while retaining continuity of every bounded spatial jet. -/
def finiteEnergyTruncationTimeField (R : ℝ) (hR : 0 < R) :
    SmoothTimeField (Icc (0 : ℝ) 1) Space Space :=
  (h.finiteEnergyTruncationSquareTimeField R hR).reparametrize unitSqrtTime

@[simp] private theorem finiteEnergyTruncationTimeField_apply (R : ℝ) (hR : 0 < R)
    (t : Icc (0 : ℝ) 1) (x : Space) :
    (h.finiteEnergyTruncationTimeField R hR).field t x =
      finiteEnergyTruncation (v · (t : ℝ)) R x := by
  change finiteEnergyTruncation (fun y ↦ v y ((Real.sqrt (t : ℝ)) ^ 2)) R x = _
  rw [Real.sq_sqrt t.property.1]

/-- The square-root reparametrized truncation is the truncation of the slice at each time. -/
private theorem finiteEnergyTruncationTimeField_field (R : ℝ) (hR : 0 < R)
    (t : Icc (0 : ℝ) 1) :
    ((h.finiteEnergyTruncationTimeField R hR).field t : Space → Space) =
      finiteEnergyTruncation (v · (t : ℝ)) R := by
  funext x
  exact h.finiteEnergyTruncationTimeField_apply R hR t x

/-- Every Comparator solution supplies the truncation family used by
the finite-energy flow argument. The uniform energy is a fixed multiple of
the reference solution's energy bound. -/
def finiteEnergyTruncationFamily : FiniteEnergyTruncationFamily v := by
  classical
  let coefficient : ℝ → SmoothTimeField (Icc (0 : ℝ) 1) Space Space := fun R ↦
    if hR : 0 < R then h.finiteEnergyTruncationTimeField R hR
    else h.finiteEnergyTruncationTimeField 1 (by norm_num)
  have hc (R : ℝ) (hR : 0 < R) (t : Icc (0 : ℝ) 1) :
      ((coefficient R).field t : Space → Space) =
        finiteEnergyTruncation (v · (t : ℝ)) R := by
    simp only [coefficient, dite_eq_left hR]
    exact h.finiteEnergyTruncationTimeField_field R hR t
  refine
    { coefficient := coefficient
      energy := truncationEnergyConstant * h.globally_bounded_energy.choose
      divergence := ?_
      memLp := ?_
      energy_bound := ?_
      agrees := ?_ }
  · intro R hR t x
    rw [hc R hR t]
    exact finiteEnergyTruncation_divergence _ (h.velocity_contDiff t t.property.1) R x
  · intro R hR t
    rw [hc R hR t]
    exact (finiteEnergyTruncation_energy_bound _ (h.velocity_contDiff t t.property.1)
      (fun x ↦ h.div_free x t t.property.1) (h.velocity_memLp t t.property.1) R hR).1
  · intro R hR t
    rw [hc R hR t]
    exact (finiteEnergyTruncation_energy_bound _ (h.velocity_contDiff t t.property.1)
      (fun x ↦ h.div_free x t t.property.1) (h.velocity_memLp t t.property.1) R hR).2.trans
      (mul_le_mul_of_nonneg_left
        (h.globally_bounded_energy.choose_spec t t.property.1).le
        truncationEnergyConstant_nonneg)
  · intro R hR t x hx
    rw [hc R hR t]
    exact finiteEnergyTruncation_eq _ (h.velocity_contDiff t t.property.1)
      (fun x ↦ h.div_free x t t.property.1) R hR x hx

end Euler.EulerExistenceAndSmoothnessR3
