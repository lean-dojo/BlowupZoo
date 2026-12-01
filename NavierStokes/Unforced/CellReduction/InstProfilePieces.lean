/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CellReduction.InstMovedParams
public import NavierStokes.Unforced.CellReduction.InstAffineStructure
import PDE.Analysis.Scalar.Inequalities

/-!
# The centre and tangent fields of the profile are flow pieces with one bound

The profile at `q` is a centre field plus `∑ qᵢ` times tangent fields, and each must be a flow
piece: jointly `C¹`, of period one in time, divergence free, bounded by `B`, with gradient at most
`B/(1 + |y|)`. For a valid profile entry,
`Breakdown.CellReduction.Instantiation.profilePiecesFlow_of` gives one `B` for all `q` with
`|qᵢ| ≤ M`, from `StepPhaseHolds` and `MovedFieldUniformDecayHolds`.
`Breakdown.CellLayerSystem.extendedCertificate_of_cell_system_condition` passes it to
`Breakdown.CellReduction.Instantiation.adjointStructure_holds_of`.

## Motivation

The profile at `q` is a centre field plus `∑ qᵢ` times tangent fields. The adjoint structure
behind the clause `adjoint_defect` asks that each of these fields be a flow piece: jointly
`C¹`, of period one in time, divergence free, bounded by `B`, with gradient at most
`B/(1 + |y|)`. Is there one `B` for all parameters in a bounded set? This module proves it. It
serves the instantiation of the extended certificate by shape data, a step of the cell layer
(question `unforced`).

## The idea

Each piece is a shape field with the radial phase `Φ + a X`, `a = ∑ rateᵢ qᵢ`, and
`|a| ≤ (∑ |rateᵢ|) M` when `|qᵢ| ≤ M`. Smoothness, periodicity and zero divergence hold for
all valid shape data. For the bound the module applies `MovedFieldUniformDecayHolds` to a
family with two parameters, the rates `(1, -1)`, the parameter `(a/2, -a/2)` and the same
field as centre and as both tangents: the tangent terms cancel and the rate is `a`. The decay
`B/(1 + |y|)` and `B/(1 + |y|)²` of the family is weaker than what a flow piece asks.

## Main results

* **all** `Breakdown.CellReduction.Instantiation.profilePiecesFlow_of`: from `StepPhaseHolds`
  and `MovedFieldUniformDecayHolds`, the proposition `ProfilePiecesFlowHolds`: for a valid
  profile entry and every `M` there is `B` such that, for all `q` with `|qᵢ| ≤ M`, the centre
  field `profileCentreAt R q` and each tangent field `profileTangentAt R q i` is a flow piece
  with the bound `B`.
* **all** `Breakdown.CellReduction.Instantiation.Internal.movedPiece_flow`: from
  `MovedFieldUniformDecayHolds`, for valid shape data and every `A` there is `B` such that the
  shape field with the phase `Φ + a X` is a flow piece with every bound `B' ≥ B`, for all
  `|a| ≤ A`.
* **general lemma** `Breakdown.CellReduction.Instantiation.Internal.pairField_eq`,
  `Breakdown.CellReduction.Instantiation.Internal.pairRate_eq`,
  `PDE.Analysis.abs_vecCons_half_neg_half_le` (in `PDE.Analysis.Scalar.Inequalities`): the family
  with two equal tangents at the parameter `(s, -s)` is the centre field; the rates `(1, -1)` at
  `(a/2, -a/2)` give `a`; the coordinates of `(a/2, -a/2)` are at most `A/2` if `|a| ≤ A`.
* **general lemma** `Breakdown.CellReduction.Instantiation.Internal.phaseRate_abs_le`:
  `|phaseRate rate q| ≤ (∑ |rateᵢ|) M` if `|qᵢ| ≤ M`.

## Relations

The module uses `Breakdown.CellReduction.Instantiation.movedParamsValid_holds` and
`Breakdown.CertCell.GivenShape.shapeParts_closed` (smoothness, periodicity and divergence of a
shape field); `Breakdown.AdjointDefect.IsFlowPiece` is defined in
`NavierStokes.Unforced.CellReduction.AdjointEntryDefs`.
`NavierStokes.Unforced.CellReduction.CellLayerBreakdownClosed` passes the result to
`Breakdown.CellReduction.Instantiation.adjointStructure_holds_of`;
`NavierStokes.Unforced.CertTorus.CertificateCorollary` uses it too.

## What stays open

Nothing: the statement is proved for all valid profile entries, given the two hypotheses,
which `NavierStokes.Unforced.CellReduction.InstStepPhase` and
`NavierStokes.Unforced.CellReduction.InstMovedDecay` prove.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory

noncomputable section

namespace Breakdown
namespace CellReduction
namespace Instantiation

open CertCell CertCell.GivenShape

namespace Internal

theorem pairField_eq (P : ShapeParams) (g : OriginProfile) (D : TimeFieldData) (s : ℝ) :
    affineField P g D (fun _ : Fin 2 => g) (fun _ => D) ![s, -s] = shapeInfoField (withOrigin P g) D := by
  funext σ y
  simp [affineField, Fin.sum_univ_two]

theorem pairRate_eq (a : ℝ) : phaseRate ![(1 : ℝ), -1] ![a / 2, -(a / 2)] = a := by
  simp [phaseRate, Fin.sum_univ_two]

/-- `|phaseRate rate q| ≤ (∑ |rateᵢ|) M` if `|qᵢ| ≤ M`. -/
theorem phaseRate_abs_le {k : ℕ} (rate q : Fin k → ℝ) {M : ℝ} (hq : ∀ i, |q i| ≤ M) :
    |phaseRate rate q| ≤ (∑ i, |rate i|) * M := by
  unfold phaseRate
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hq i) (abs_nonneg _)

/-- If `MovedFieldUniformDecayHolds` holds, the shape fields with the radial phase
`P.radialPhase + a moving` are flow pieces with one bound for all `|a| ≤ A`. For valid shape
parameters `P`, a radial phase `moving`, a valid origin profile `g`, valid field data `D` and every
`A` there is `B` such that `shapeInfoField (withOrigin (movedParams P moving a) g) D` is a flow
piece with every bound `B' ≥ B`, for all `|a| ≤ A`. `MovedFieldUniformDecayHolds` is the uniform
decay of the affine field with a moved phase and of its first two derivatives, for `|qᵢ| ≤ M`. -/
theorem movedPiece_flow (hdecay : MovedFieldUniformDecayHolds) {P : ShapeParams} {moving : ℝ → ℝ}
    (hP : IsShapeParams P) (hm : IsRadialPhase moving) {g : OriginProfile} {D : TimeFieldData}
    (hg : IsOriginProfile g) (hD : IsTimeFieldData D) (A : ℝ) :
    ∃ B : ℝ, ∀ B', B ≤ B' → ∀ a : ℝ, |a| ≤ A →
      AdjointDefect.IsFlowPiece (shapeInfoField (withOrigin (movedParams P moving a) g) D) B' := by
  obtain ⟨B, hB⟩ := hdecay P moving ![(1 : ℝ), -1] g D (fun _ => g) (fun _ => D) (A / 2) hP hm hg
    (fun _ => hg) hD (fun _ => hD)
  refine ⟨max B 0, fun B' hB' a ha => ?_⟩
  have hB'0 : 0 ≤ B' := (le_max_right B 0).trans hB'
  have hBB' : B ≤ B' := (le_max_left B 0).trans hB'
  have hPa : IsShapeParams (withOrigin (movedParams P moving a) g) :=
    withOrigin_valid (movedParamsValid_holds P moving a hP hm) hg
  obtain ⟨hs, hper, -, -⟩ := shapeParts_closed.field_smooth _ _ hPa hD
  refine ⟨hs, hper, shapeParts_closed.field_divergence _ _ hPa hD, fun σ y => ?_⟩
  obtain ⟨h1, h2, -⟩ := hB _ (abs_vecCons_half_neg_half_le ha) σ y
  rw [pairRate_eq, pairField_eq] at h1 h2
  have q1 : 0 < 1 + ‖y‖ := by positivity
  have q1' : 1 ≤ 1 + ‖y‖ := by linarith [norm_nonneg y]
  have q2 : 1 + ‖y‖ ≤ (1 + ‖y‖) ^ 2 := by nlinarith
  refine ⟨h1.trans ?_, h2.trans ?_⟩
  · calc B / (1 + ‖y‖) ≤ B' / (1 + ‖y‖) := div_le_div_of_nonneg_right hBB' q1.le
      _ ≤ B' := div_le_self hB'0 q1'
  · calc B / (1 + ‖y‖) ^ 2 ≤ B' / (1 + ‖y‖) ^ 2 := div_le_div_of_nonneg_right hBB' (by positivity)
      _ ≤ B' / (1 + ‖y‖) := div_le_div_of_nonneg_left hB'0 q1 q2

end Internal

open _root_.Breakdown.CellReduction.Instantiation.Internal

/-- `StepPhaseHolds` and `MovedFieldUniformDecayHolds` imply `ProfilePiecesFlowHolds`: the centre
and tangent fields of a profile are flow pieces with one bound. For a valid profile entry `R` and
every `M` there is `B` such that, for all `q` with `|qᵢ| ≤ M`, the centre field
`profileCentreAt R q` and each tangent field `profileTangentAt R q i` is a flow piece with the bound
`B`. `StepPhaseHolds` says that the step phase of a valid step profile is a radial phase, and
`MovedFieldUniformDecayHolds` is the uniform decay of the affine field with a moved phase and of its
first two derivatives. -/
theorem profilePiecesFlow_of (hstep : StepPhaseHolds) (hdecay : MovedFieldUniformDecayHolds) :
    ProfilePiecesFlowHolds := by
  intro k C nE nM D R M hR
  have hm : IsRadialPhase R.moving :=
    (hstep R.params.chartLength R.stepEdge R.step hR.params_valid.chartLength_pos hR.step_valid).1
  obtain ⟨B0, h0⟩ := movedPiece_flow hdecay hR.params_valid hm hR.centreOrigin_valid hR.centre_valid
    ((∑ i, |R.rate i|) * M)
  have hi := fun i => movedPiece_flow hdecay hR.params_valid hm (hR.tangentOrigin_valid i)
    (hR.tangent_valid i) ((∑ i, |R.rate i|) * M)
  choose Bi hBi using hi
  have hsum : 0 ≤ ∑ i, |Bi i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  refine ⟨|B0| + ∑ i, |Bi i|, fun q hq => ?_⟩
  have ha := phaseRate_abs_le R.rate q hq
  refine ⟨h0 _ ((le_abs_self B0).trans (le_add_of_nonneg_right hsum)) _ ha, fun i => ?_⟩
  refine hBi i _ ?_ _ ha
  calc Bi i ≤ |Bi i| := le_abs_self _
    _ ≤ ∑ j, |Bi j| := Finset.single_le_sum (f := fun j => |Bi j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
    _ ≤ |B0| + ∑ j, |Bi j| := le_add_of_nonneg_left (abs_nonneg _)

end Instantiation
end CellReduction
end Breakdown
