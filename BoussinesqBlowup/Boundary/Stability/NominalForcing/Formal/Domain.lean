module

public import BoussinesqBlowup.Boundary.Stability.NominalForcing.Formal.History
public import BoussinesqBlowup.Boundary.Analysis.EnergyBootstrap
public import BoussinesqBlowup.Boundary.WellPosedness.Existence
import Mathlib.Tactic

/-!
# The nominal energy and stream domain under history contraction

## Motivation
Does reflecting and contracting the independent perturbation history keep the bootstrap tests?

## The idea
Scale the remainder and the total state together. Every scalar trace and spatial observation
scales, and so does each side of the stream reconstruction.

## Main results
* `energy₄_smul_le_of_abs_le_one` (all): contraction preserves the energy cap for regular traces.
* `nominalStream_of_scaledHistory` (all): the stream, parity and strain constraints survive.
* `nominalCoefficient_of_scaledHistory` (all): both contracted histories obey the nominal caps.

## Relations
Uses `energy₄_eq_iSup`, `streamDuhamel_scale_history` and `IsHalfPlaneStream.const_mul_comp_smul`.

## What stays open
Test histories need not be solution histories. Numerical endpoint prices are separate.
-/

@[expose] public noncomputable section

open Set

namespace Boussinesq.BoundaryBlowup

/-- The vorticity strain is homogeneous even for the totalized quadrant integral. -/
theorem strainAtOrigin_smul (factor : ℝ) (field : ℝ^2 → ℝ) :
    strainAtOrigin (factor • field) = factor * strainAtOrigin field := by
  have move (point : ℝ^2) : strainKernel point * (factor • field) point =
      factor * (strainKernel point * field point) := by simp only [Pi.smul_apply, smul_eq_mul]; ring
  simp only [strainAtOrigin, move, MeasureTheory.integral_const_mul]
  ring

/-- Contracting both states contracts all sixteen observations, including the mixed traces of the
total state, hence cannot increase the possibly infinite energy. -/
theorem energy₄_smul_le_of_abs_le_one (remainder total : PerturbationState)
    (eta : IsSmoothToBoundary 2 total.eta) (omega : IsSmoothToBoundary 2 total.omega)
    {factor : ℝ} (small : |factor| ≤ 1) :
    energy₄ (factor • remainder) (factor • total) ≤ energy₄ remainder total := by
  have trace (field : ℝ^2 → ℝ) (smooth : IsSmoothToBoundary 2 field) :
      mixedDerivAtOrigin (factor • field) = factor * mixedDerivAtOrigin field := by
    obtain ⟨extension, regular, agree⟩ := smooth
    have same : Set.EqOn (factor • field) (factor • extension) upperHalfPlane :=
      fun point member ↦ congrArg (factor * ·) (agree member)
    rw [mixedDerivAtOrigin_congr same, mixedDerivAtOrigin_congr agree]
    simpa using mixedDerivAtOrigin_sum_smul ({()} : Finset Unit) (fun _ ↦ factor)
      (fun _ ↦ extension) (fun _ _ ↦ regular)
  have cutoff (field : ℝ^2 → ℝ) : (fun y ↦ factor * field y * odeCutoff y) =
      factor • fun y ↦ field y * odeCutoff y := by funext y; exact mul_assoc ..
  have scalars (index : Fin 6) : scalarFunctional (factor • remainder) (factor • total) index =
      factor * scalarFunctional remainder total index := by
    fin_cases index <;> simp [scalarFunctional, PerturbationState.smul_omega,
      PerturbationState.smul_eta, cutoff, strainAtOrigin_smul, trace _ eta, trace _ omega]
  have obs (index : EnergyComponent) (point : index.Point) :
      index.value (factor • remainder) (factor • total) point =
        factor * index.value remainder total point := by
    cases index <;> simp only [EnergyComponent.value, PerturbationState.smul_component,
      PerturbationState.smul_omega, Pi.smul_apply, smul_eq_mul, scalars] <;> ring
  simp only [energy₄_eq_iSup]
  refine iSup_le fun index ↦ iSup₂_le fun point member ↦ le_iSup_of_le index
    (le_iSup₂_of_le point member (ENNReal.ofReal_le_ofReal ?_))
  rw [obs, abs_mul]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg _) small) index.scale_pos.le

/-- Whole-history scaling preserves all non-energy constraints of the nonlinear stream test,
including its exact perturbation origin strain. The frozen error stream is not scaled. -/
theorem nominalStream_of_scaledHistory (data : FiniteRankData) (history : data.Mode → ℝ → ℝ)
    (time factor : ℝ) (remainder total : PerturbationState) (part full : ℝ^2 → ℝ)
    (odd : IsTangentiallyOdd remainder.omega) (stream : IsHalfPlaneStream remainder.omega part)
    (split : ∀ y, full y = part y + (∑ m, streamDuhamel (history m) (data.solutionStream m) time) y)
    (regular : ContDiffOn ℝ 2 full {y | 0 ≤ y 1})
    (strain : streamStrain full = strainAtOrigin total.omega) :
    IsTangentiallyOdd (factor • remainder).omega ∧
    IsHalfPlaneStream (factor • remainder).omega (factor • part) ∧
    (∀ y, (factor • full) y = (factor • part) y +
      (∑ m, streamDuhamel (fun r ↦ factor * history m r) (data.solutionStream m) time) y) ∧
    streamStrain (factor • full) = strainAtOrigin (factor • total).omega := by
  refine ⟨fun point member ↦ ?_, ?_, fun point ↦ ?_, ?_⟩
  · simp only [PerturbationState.smul_omega, Pi.smul_apply, smul_eq_mul, odd point member, mul_neg]
  · rw [PerturbationState.smul_omega]
    simpa only [one_smul, one_pow, div_one, Pi.smul_def, smul_eq_mul] using
      stream.const_mul_comp_smul factor zero_lt_one
  · simp only [streamDuhamel_scale_history, ← Finset.smul_sum, Pi.smul_apply, smul_eq_mul,
      split point, mul_add]
  · rw [(streamVelocity_strain_scale_history full regular factor).2, strain,
      PerturbationState.smul_omega, strainAtOrigin_smul]

/-- Any contracted history with `|factor| q ≤ 1` obeys the nominal caps, independently of signs. -/
theorem nominalCoefficient_of_scaledHistory {ι : Type*} (history : ι → ℝ → ℝ) (price : ι → ℝ)
    {radius time factor : ℝ} (small : |factor| * radius ≤ 1) (nonneg : ∀ m, 0 ≤ price m)
    (bound : ∀ m, ∀ r ∈ Icc 0 time, |history m r| ≤ radius * price m) :
    ∀ m, ∀ r ∈ Icc 0 time, |factor * history m r| ≤ price m := by
  intro mode stamp member
  rw [abs_mul]
  calc
    _ ≤ |factor| * (radius * price mode) :=
      mul_le_mul_of_nonneg_left (bound _ _ member) (abs_nonneg _)
    _ = (|factor| * radius) * price mode := (mul_assoc ..).symm
    _ ≤ price mode := mul_le_of_le_one_left (nonneg _) small

end Boussinesq.BoundaryBlowup
