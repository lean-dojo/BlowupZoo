module

public import BoussinesqBlowup.Boundary.Interfaces.Bundle
public import BoussinesqBlowup.Boundary.FiniteRank.Bounds
public import BoussinesqBlowup.Boundary.Stability.ModeErrors
public import BoussinesqBlowup.Boundary.Stream.Linearity

/-!
# A nominal combined velocity price covers both completed entries

## Motivation
Can a bound on the sum of the perturbation and a fixed Poisson velocity pay the
sum of their effective prices without rounding up two separate estimates?

## The idea
Scale the perturbation to either sign at the nominal energy while leaving the fixed
source unchanged. For real scalar observations the larger absolute sum is the sum
of the absolute values. The resulting common ceiling covers every sample and hence
the least price. The optional stored floors must also fit this ceiling.

## Main results
* `energy₃_smul_le` (all): the weighted one- and two-point terms scale by the absolute scalar.
* `Budgets.remainderBound_le_of_signed_test` (all): a combined nominal scalar test covers
  the completed weighted velocity entry of `Budgets.forProfile`.

## Relations
Uses `VelocityApproximation.physicalRemainderPrice_le`, `IsHalfPlaneStream.const_smul`,
`VelocityApproximation.remainder_sum_smul` and the weighted norm and seminorm bounds.

## What stays open
The individual cell estimates must bound these physical velocities for every nominal
input. A set of observed histories does not bound the operator on its entire domain.
-/

public noncomputable section

namespace Boussinesq.BoundaryBlowup

open scoped ENNReal

/-- Multiplication scales each weighted observation before its supremum is taken. -/
theorem energy₃_smul_le (factor : ℝ) (state : PerturbationState) :
    energy₃ (factor • state) ≤ ‖factor‖ₑ * energy₃ state := by
  have swap (price val : ℝ≥0∞) : ‖factor‖ₑ * (price * val) = price * (‖factor‖ₑ * val) :=
    mul_left_comm ..
  simp only [energy₃, energy₂, energy₁, PerturbationState.smul_component,
    PerturbationState.smul_omega, mul_max, ENNReal.mul_iSup]
  conv_rhs => simp only [swap, mul_max]
  gcongr <;> first | exact weightedNorm_smul_le .. | exact weightedHolder_smul_le ..

/-- Keep the frozen source fixed and test both perturbation signs at the same energy.
For one component this pays the completed perturbation and Poisson prices together. -/
theorem Budgets.remainderBound_le_of_signed_test {D : FiniteRankData} (raw : Budgets D)
    (P : FrozenProfile) (f : VelocityComponent) {x : ℝ^2} (hx : x ∈ quadrant)
    {threshold ceiling fixed : ℝ} (positive : 0 < threshold)
    (hf : fixed = f.supWeight x *
      D.approx.remainder P.poissonErrorRemainder P.poissonErrorRemainderStream f x)
    (fixed_le : |fixed| ≤ ceiling) (raw_fixed : raw.forcingInput.poissonVelocity f x ≤ |fixed|)
    (raw_le : raw.forcingInput.vorticityVelocity f x * threshold + |fixed| ≤ ceiling)
    (tested : ∀ (state : PerturbationState) stream, IsTangentiallyOdd state.omega →
      IsHalfPlaneStream state.omega stream → energy₃ state ≤ ENNReal.ofReal threshold →
      |fixed + f.supWeight x * D.approx.remainder state.omega stream f x| ≤ ceiling) :
    (raw.forProfile P).forcing.remainderBound threshold x f ≤ ceiling := by
  classical
  have hp : D.approx.physicalRemainderPrice f x ≤ (ceiling - |fixed|) / threshold := by
    apply D.approx.physicalRemainderPrice_le (div_nonneg (sub_nonneg.mpr fixed_le) positive.le)
    intro state stream energy he odd hs bound
    let value := f.supWeight x * D.approx.remainder state.omega stream f x
    have scale (factor : ℝ) (hf' : |factor| * energy = threshold) :
        |fixed + factor * value| ≤ ceiling := by
      have parity : IsTangentiallyOdd (factor • state).omega := fun y hy ↦ by
        simp only [PerturbationState.smul_omega, Pi.smul_apply, smul_eq_mul, odd y hy, mul_neg]
      have hen := (energy₃_smul_le factor state).trans (mul_le_mul_right bound ‖factor‖ₑ)
      rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (abs_nonneg _), hf'] at hen
      have obs := tested (factor • state) (factor • stream) parity (hs.const_smul factor) hen
      have hlin := congrFun (congrFun (D.approx.remainder_sum_smul ({()} : Finset Unit)
        (fun _ ↦ factor) (fun _ ↦ state.omega) (fun _ ↦ stream) (fun _ _ ↦ hs.contDiffOn)) f) x
      simp only [Finset.sum_singleton] at hlin
      simpa only [PerturbationState.smul_omega, hlin, mul_left_comm (f.supWeight x) factor,
        value] using obs
    have ratio := div_pos positive he
    have plus := abs_le.mp (scale (threshold / energy)
      (by rw [abs_of_pos ratio, div_mul_cancel₀ _ he.ne']))
    have minus := abs_le.mp (scale (-(threshold / energy))
      (by rw [abs_neg, abs_of_pos ratio, div_mul_cancel₀ _ he.ne']))
    change |value| ≤ _
    have split : (threshold / energy) * |value| ≤ ceiling - |fixed| := by
      rcases le_total 0 fixed with sign | sign <;> rcases le_total 0 value with vs | vs <;>
        simp only [abs_of_nonneg, abs_of_nonpos, sign, vs] <;>
        linarith only [plus.1, plus.2, minus.1, minus.2]
    calc |value| = (threshold / energy * |value|) * (energy / threshold) := by field_simp
         _ ≤ (ceiling - |fixed|) * (energy / threshold) :=
           mul_le_mul_of_nonneg_right split (div_nonneg he.le positive.le)
         _ = _ := by ring
  change (if x ∈ quadrant then max _ _ else _) * threshold +
    (if x ∈ quadrant then max _ _ else _) ≤ _
  rw [ite_eq_left hx, ite_eq_left hx]
  change max (raw.forcingInput.vorticityVelocity f x) (D.approx.physicalRemainderPrice f x) *
    threshold + max (raw.forcingInput.poissonVelocity f x) |f.supWeight x *
      D.approx.remainder P.poissonErrorRemainder P.poissonErrorRemainderStream f x| ≤ ceiling
  rw [← hf, max_eq_right raw_fixed, max_mul_of_nonneg _ _ positive.le]
  exact add_le_of_le_sub_right
    (max_le (le_sub_right_of_add_le raw_le) ((le_div_iff₀ positive).mp hp))

end Boussinesq.BoundaryBlowup
