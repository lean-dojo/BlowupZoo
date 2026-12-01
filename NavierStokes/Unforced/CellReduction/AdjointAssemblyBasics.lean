/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CellReduction.AdjointAssemblyStatements
public import NavierStokes.Unforced.Space.Calculus

/-!
# Basic facts on the field classes of the adjoint defect: slices, constants, sums

Adjoint fields, curl potentials, residual fields, potential data and flow pieces keep their class
when the constant is enlarged, and flow pieces are closed under sums and scalar multiples.
`Breakdown.AdjointDefect.Internal.flowPiece_sum` says that a combination `Σ cᵢ fᵢ` of flow pieces
with one constant `D` is a flow piece with the constant `(Σ |cᵢ|) D`.
`NavierStokes.Unforced.CellReduction.AdjointAssembly` and
`NavierStokes.Unforced.CellReduction.AdjointFreeShift` use these lemmas when they enlarge constants
and add pieces of the profile.

## Motivation

The classes of fields of the adjoint defect carry constants, and the assembly of the clause
`adjoint_defect` must enlarge constants and add fields of one class. This module proves these
closure facts, and the calculus of time slices of fields that are `C¹` in time and space
jointly. It serves the cell chain, in the step from a cell system to an extended certificate
(question `unforced`).

## The idea

If `(σ, y) ↦ f σ y` is `C¹`, then each slice `f σ` is differentiable, its derivative is the
space part of the joint derivative and is continuous in `(σ, y)`, and the same holds for the
derivative in time. Each of the classes `IsAdjointField`, `IsCurlPotential`, `IsResidualField`
and `IsPotentialData` is monotone in its constant, because the constant stands only on the
right of decay bounds. A flow piece is a `C¹`, time periodic, divergence-free field with
`|W| ≤ D` and `|∇W| ≤ D/(1 + |y|)`. Flow pieces are closed under sums and scalar multiples,
with the constants `D₁ + D₂`, `|c| D` and `(Σ |cᵢ|) D`.

## Main results

* **general lemma** `Breakdown.AdjointDefect.Internal.adjointField_mono`,
  `Breakdown.AdjointDefect.Internal.curlPotential_mono`,
  `Breakdown.AdjointDefect.Internal.residualField_mono`,
  `Breakdown.AdjointDefect.Internal.potentialData_mono`: a member of a class with the constant
  `C` is a member of the class with every constant `C' ≥ C`.
* **general lemma** `Breakdown.AdjointDefect.Internal.flowPiece_add`,
  `Breakdown.AdjointDefect.Internal.flowPiece_sum`,
  `Breakdown.AdjointDefect.Internal.flowPiece_congr`, `Breakdown.AdjointDefect.flow_D_nonneg` (in
  `NavierStokes.Unforced.CellReduction.AdjointEntryDefs`): sums and finite combinations of flow
  pieces are flow pieces, the class depends only on the values of the field, and `0 ≤ D`.

and 6 further lemmas.

## Relations

The classes are defined in `NavierStokes.Unforced.CellReduction.AdjointEntryDefs`; the module
imports them through `NavierStokes.Unforced.CellReduction.AdjointAssemblyStatements`.
`NavierStokes.Unforced.CellReduction.AdjointAssembly`,
`NavierStokes.Unforced.CellReduction.AdjointAssemblyCentre`,
`NavierStokes.Unforced.CellReduction.AdjointAssemblyFields`,
`NavierStokes.Unforced.CellReduction.AdjointFreeShift` and
`NavierStokes.Unforced.CellReduction.AdjointPotentialBound` use the results.

The module uses the shared lemma `Breakdown.joint_differentiableAt` of
`NavierStokes.Unforced.Space.Calculus`.

## What stays open

Nothing: the lemmas are proved in full generality as stated.
-/

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory

noncomputable section

namespace Breakdown

namespace AdjointDefect

namespace Internal

theorem adjointField_mono {ζ : ℝ → Space → Space} {C C' γ : ℝ} (h : IsAdjointField ζ C γ) (hC : C ≤ C') :
    IsAdjointField ζ C' γ := by
  refine ⟨h.rate_gt, h.smooth, h.periodic, h.divergence_free, h.second_weak, fun σ y => ?_, fun σ => ?_,
    h.second_differentiable⟩
  · obtain ⟨h1, h2, h3⟩ := h.decay σ y
    have p1 : 0 < (1 + ‖y‖) ^ γ := by positivity
    have p2 : 0 < (1 + ‖y‖) ^ (γ + 1) := by positivity
    exact ⟨h1.trans (div_le_div_of_nonneg_right hC p1.le), h2.trans (div_le_div_of_nonneg_right hC p1.le),
      h3.trans (div_le_div_of_nonneg_right hC p2.le)⟩
  · filter_upwards [h.second_decay σ] with y hy
    have p1 : 0 < (1 + ‖y‖) ^ γ := by positivity
    exact hy.trans (div_le_div_of_nonneg_right hC p1.le)

theorem curlPotential_mono {ζ A : ℝ → Space → Space} {C C' β : ℝ} (h : IsCurlPotential ζ A C β) (hC : C ≤ C') :
    IsCurlPotential ζ A C' β := by
  refine ⟨h.rate_gt, h.smooth, h.periodic, h.curl_eq, fun σ y => ?_⟩
  obtain ⟨h1, h2, h3⟩ := h.decay σ y
  have p1 : 0 < (1 + ‖y‖) ^ β := by positivity
  have p2 : 0 < (1 + ‖y‖) ^ (β + 1) := by positivity
  exact ⟨h1.trans (div_le_div_of_nonneg_right hC p1.le), h2.trans (div_le_div_of_nonneg_right hC p1.le),
    h3.trans (div_le_div_of_nonneg_right hC p2.le)⟩

theorem residualField_mono {T : ℝ → Space → Space} {K : ℝ → Space → (Space →L[ℝ] Space)} {C C' γ : ℝ}
    (h : IsResidualField T K C γ) (hC : C ≤ C') : IsResidualField T K C' γ := by
  refine ⟨h.rate_gt, h.residual_measurable, h.flux_measurable, h.flux_weak, fun σ y => ?_, fun σ => ?_⟩
  · obtain ⟨h1, h2⟩ := h.decay σ y
    have p1 : 0 < (1 + ‖y‖) ^ γ := by positivity
    have p2 : 0 < (1 + ‖y‖) ^ (γ + 1) := by positivity
    exact ⟨h1.trans (div_le_div_of_nonneg_right hC p1.le), h2.trans (div_le_div_of_nonneg_right hC p2.le)⟩
  · filter_upwards [h.flux_div_decay σ] with y hy
    have p1 : 0 < (1 + ‖y‖) ^ γ := by positivity
    exact hy.trans (div_le_div_of_nonneg_right hC p1.le)

theorem potentialData_mono {p : PotentialData} {C C' : ℝ} (h : IsPotentialData p C) (hC : C ≤ C') :
    IsPotentialData p C' := by
  refine ⟨h.theta_smooth, h.phi_smooth, h.flux_measurable, h.pressure_measurable, h.theta_weak, h.phi_weak,
    h.flux_weak, h.pressure_weak, fun σ y => ?_, fun σ => ?_⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h.value_decay σ y
    have q1 : 0 < (1 + ‖y‖) ^ 2 := by positivity
    have q2 : 0 < (1 + ‖y‖) ^ 3 := by positivity
    have q3 : 0 < 1 + ‖y‖ := by positivity
    exact ⟨h1.trans (div_le_div_of_nonneg_right hC q1.le), h2.trans (div_le_div_of_nonneg_right hC q2.le),
      h3.trans (div_le_div_of_nonneg_right hC q3.le), h4.trans (div_le_div_of_nonneg_right hC q1.le),
      h5.trans (div_le_div_of_nonneg_right hC q1.le), h6.trans (div_le_div_of_nonneg_right hC q1.le)⟩
  · filter_upwards [h.second_decay σ] with y hy
    obtain ⟨h1, h2, h3, h4, h5⟩ := hy
    have q1 : 0 < (1 + ‖y‖) ^ 2 := by positivity
    have q2 : 0 < (1 + ‖y‖) ^ 3 := by positivity
    have q4 : 0 < (1 + ‖y‖) ^ 4 := by positivity
    exact ⟨h1.trans (div_le_div_of_nonneg_right hC q4.le), h2.trans (div_le_div_of_nonneg_right hC q2.le),
      h3.trans (div_le_div_of_nonneg_right hC q1.le), h4.trans hC, h5.trans hC⟩

theorem flowPiece_mono {W : ℝ → Space → Space} {D D' : ℝ} (h : IsFlowPiece W D) (hD : D ≤ D') :
    IsFlowPiece W D' := by
  refine ⟨h.smooth, h.periodic, h.divergence_free, fun σ y => ?_⟩
  obtain ⟨h1, h2⟩ := h.decay σ y
  have q : 0 < 1 + ‖y‖ := by positivity
  exact ⟨h1.trans hD, h2.trans (div_le_div_of_nonneg_right hD q.le)⟩

theorem flowPiece_congr {W W' : ℝ → Space → Space} {D : ℝ} (h : IsFlowPiece W D)
    (he : ∀ σ y, W σ y = W' σ y) : IsFlowPiece W' D := by
  have : W = W' := funext fun σ => funext fun y => he σ y
  exact this ▸ h

theorem flowPiece_zero : IsFlowPiece (fun _ _ => 0) 0 := by
  refine ⟨contDiff_const, fun _ _ => rfl, fun σ y => ?_, fun σ y => ?_⟩
  · simp [divergenceAt]
  · simp

theorem flowPiece_add {A B : ℝ → Space → Space} {D₁ D₂ : ℝ} (hA : IsFlowPiece A D₁) (hB : IsFlowPiece B D₂) :
    IsFlowPiece (fun σ y => A σ y + B σ y) (D₁ + D₂) := by
  refine ⟨hA.smooth.add hB.smooth, fun σ y => by simp [hA.periodic σ y, hB.periodic σ y], fun σ y => ?_,
    fun σ y => ?_⟩
  · have ha := joint_differentiableAt hA.smooth σ y
    have hb := joint_differentiableAt hB.smooth σ y
    have e : divergenceAt (fun y => A σ y + B σ y) y = divergenceAt (A σ) y + divergenceAt (B σ) y := by
      unfold divergenceAt
      rw [(show fderiv ℝ (fun y => A σ y + B σ y) y = fderiv ℝ (A σ) y + fderiv ℝ (B σ) y from
        (ha.hasFDerivAt.add hb.hasFDerivAt).fderiv), ← Finset.sum_add_distrib]
      rfl
    rw [e, hA.divergence_free, hB.divergence_free, add_zero]
  · have ha := joint_differentiableAt hA.smooth σ y
    have hb := joint_differentiableAt hB.smooth σ y
    obtain ⟨a1, a2⟩ := hA.decay σ y
    obtain ⟨b1, b2⟩ := hB.decay σ y
    refine ⟨(norm_add_le _ _).trans (add_le_add a1 b1), ?_⟩
    rw [(show fderiv ℝ (fun y => A σ y + B σ y) y = fderiv ℝ (A σ) y + fderiv ℝ (B σ) y from
        (ha.hasFDerivAt.add hb.hasFDerivAt).fderiv), add_div]
    exact (norm_add_le _ _).trans (add_le_add a2 b2)

theorem flowPiece_smul {A : ℝ → Space → Space} {D : ℝ} (hA : IsFlowPiece A D) (c : ℝ) :
    IsFlowPiece (fun σ y => c • A σ y) (|c| * D) := by
  refine ⟨hA.smooth.const_smul c, fun σ y => by simp [hA.periodic σ y], fun σ y => ?_, fun σ y => ?_⟩
  · have ha := joint_differentiableAt hA.smooth σ y
    have e : divergenceAt (fun y => c • A σ y) y = c * divergenceAt (A σ) y := by
      unfold divergenceAt
      rw [(show fderiv ℝ (fun y => c • A σ y) y = c • fderiv ℝ (A σ) y from
        (ha.hasFDerivAt.const_smul c).fderiv), Finset.mul_sum]
      rfl
    rw [e, hA.divergence_free, mul_zero]
  · have ha := joint_differentiableAt hA.smooth σ y
    obtain ⟨a1, a2⟩ := hA.decay σ y
    refine ⟨?_, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left a1 (abs_nonneg c)
    · rw [(show fderiv ℝ (fun y => c • A σ y) y = c • fderiv ℝ (A σ) y from
        (ha.hasFDerivAt.const_smul c).fderiv), norm_smul, Real.norm_eq_abs, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left a2 (abs_nonneg c)

theorem flowPiece_sum {ι : Type*} (s : Finset ι) (c : ι → ℝ) (f : ι → ℝ → Space → Space) {D : ℝ}
    (hf : ∀ i ∈ s, IsFlowPiece (f i) D) :
    IsFlowPiece (fun σ y => ∑ i ∈ s, c i • f i σ y) ((∑ i ∈ s, |c i|) * D) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using flowPiece_zero
  | insert a s ha ih =>
    have h1 := flowPiece_smul (hf a (Finset.mem_insert_self a s)) (c a)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    refine flowPiece_congr (flowPiece_mono (flowPiece_add h1 h2) (le_of_eq ?_)) (fun σ y => ?_)
    · rw [Finset.sum_insert ha, add_mul]
    · rw [Finset.sum_insert ha]

end Internal

end AdjointDefect

end Breakdown
