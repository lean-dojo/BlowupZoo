/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.CertCell.AssemblyRowExpansionRestTests
public import NavierStokes.Unforced.CertCell.TailAngularPlane
public import NavierStokes.Unforced.Cert.CoerciveModeL2
public import NavierStokes.Unforced.Cert.CoerciveSmoothMuDecay
public import NavierStokes.Unforced.Cert.CoerciveBase
public import PDE.Analysis.MeasureTheory.Integrability
public import PDE.Analysis.Scalar.Sums

/-!
# The actuator piece of the row expansion

The rows of a cell use a model of each actuator, and the difference enters the row identity as the
actuator piece. The main result is `Breakdown.CertCell.Assembly.actuatorPieceBound_holds`: under
`RowConditions` and `RowFunctionalConditions`, the inverse weighted square of this piece, for the
Gram matrix scaled by `actuatorCost`, is at most `actuatorCost · actuatorErr · ∑ κ_l²`.
`NavierStokes.Unforced.CertCell.CellLayerClosed` passes it to
`Breakdown.CertCell.Assembly.rowMomentExpansion_of_parts`.

## Motivation

The rows of a cell use a model of each actuator (auxiliary force) in place of the actuator
itself. The difference enters the row identity as the actuator piece. This module bounds the
piece by the multipliers `κ` and the error of the model. It serves the cell calculus of the
chain from a cell system (question `unforced`): the row moment expansion.

## The idea

The actuator piece of the row `i` is `∑_l κ_l` times the difference of the row moments of the
actuator `l` and of its model. It vanishes on rows whose label is not in `actuatorRows`
(condition `actuator_off_rows`). On the other rows it is the moment, against the test of the
row, of the function `actDiff = ∑_l κ_l (mode of the actuator - mode of the model)`. The norm
of a vector of moments in the inverse Gram matrix of the tests is at most the weighted `L²`
norm of the function, label by label. By the inequality of Cauchy
`|∑ κ_l d_l|² ≤ (∑ κ_l²) ∑ |d_l|²`, and the condition `actuator_err` bounds the sum of the
squared differences over the cell by `actuatorErr`.

## Main results

* **all** `Breakdown.CertCell.Assembly.actuatorPieceBound_holds`: the proposition
  `ActuatorPieceBoundHolds`. Its hypotheses are `CellStatesIn`, `AssemblyRegular`,
  `TrueFieldRegular`, `RowConditions` and `RowFunctionalConditions`. For every cell and cell
  tuple, the inverse weighted square of the actuator piece for the Gram matrix scaled by
  `actuatorCost` is at most `actuatorCost · actuatorErr · ∑ κ_l²`.
* **all** `Breakdown.CertCell.Assembly.Internal.ActuatorPiece.piece_eq`: on a valid cell box,
  if the rows outside `actuatorRows` agree for the actuators and their models and the modes
  of both are measurable and square integrable with the weight `r`, then the actuator piece of
  each row is the moment of `actDiff` against the test of the row.
* **definition** `Breakdown.CertCell.Assembly.Internal.ActuatorPiece.actDiff`: the function
  `∑_l κ_l (labelVel of the actuator - labelVel of the model)` for labels in `actuatorRows`,
  and zero for the other labels.
* **all** `Breakdown.CertCell.Assembly.Internal.ActuatorPiece.actDiff_weighted_le`:
  `r ∑_c |actDiff_c|² ≤ (∑ κ_l²) r ∑_l ∑_c |difference of the modes|²` for `r ≥ 0`.
* **general lemma** `Breakdown.CertCell.Assembly.Internal.ActuatorPiece.labelVel_norm_le`,
  `Breakdown.CertCell.Assembly.Internal.ActuatorPiece.labelVel_aesm_rect`: a mode of a bounded
  field is bounded by the same constant, and a mode of a measurable field is measurable on
  the rectangle of a valid cell box.

And 5 further lemmas: a bound for a rotated coordinate, the rectangle lies in the half plane
up to a null set, integrability of `r |g|²` for bounded `g`, and two weighted inequalities for
sums.

## Relations

`Breakdown.CertCell.Assembly.ActuatorPieceBoundHolds` and `actuatorPiece` are stated in
`NavierStokes.Unforced.CertCell.AssemblyRowParts`. The bound of a vector of moments is
`Breakdown.CertCell.Assembly.scaled_rows_le` of
`NavierStokes.Unforced.CertCell.AssemblyRowExpansionRestTests`.
`NavierStokes.Unforced.CertCell.CellLayerClosed` passes `actuatorPieceBound_holds` to
`Breakdown.CertCell.Assembly.rowMomentExpansion_of_parts`.

The module uses the shared lemmas `PDE.Analysis.norm_sum_ofReal_mul_sq_le` of
`PDE.Analysis.Scalar.Sums`.

## What stays open

The error bound `actuator_err` of the actuator models and the agreement of the rows outside
`actuatorRows` are fields of `RowFunctionalConditions`, a condition on the entries of a cell
system. The boundedness and measurability of the actuators come from `AssemblyRegular`.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Matrix
open scoped ComplexOrder

noncomputable section

namespace Breakdown

namespace CertCell

namespace Assembly

namespace Internal

namespace ActuatorPiece

open CellCert.CellAnalysis CellCert.CellFormula CellCalculus

theorem rot_coord_abs_le (φ : ℝ) (x : Space) (c : Fin 3) : |axialRot (-φ) x c| ≤ ‖x‖ := by
  have h := PiLp.norm_apply_le (axialRot (-φ) x) c
  rw [Real.norm_eq_abs, rot_norm] at h
  exact h

theorem labelVel_norm_le (m : ℕ) (ι : ℤ × ℤ) {b : ℝ → Space → Space} {B : ℝ} (hb : ∀ σ y, ‖b σ y‖ ≤ B)
    (p : ℝ × ℝ) (c : Fin 3) : ‖labelVel m ι b p c‖ ≤ B := by
  unfold labelVel modeVel
  exact modeAverage_norm_le _ _ _
    (fun τ φ => (rot_coord_abs_le φ _ c).trans (hb _ _))

theorem labelVel_aesm_rect (m : ℕ) (ι : ℤ × ℤ) {b : ℝ → Space → Space}
    (hb : AEStronglyMeasurable (fun z : ℝ × Space => b z.1 z.2) volume) {K : CellBox} (hK : IsCellBox K)
    (c : Fin 3) : AEStronglyMeasurable (fun p => labelVel m ι b p c) (volume.restrict K.rect) := by
  have h := (TailBand.Internal.AngularPlane.aestronglyMeasurable_orbitAverage hb (labelHarmonic m ι)
    (fun φ x => axialRot (-φ) x c) (continuous_rotCoord c)).const_mul
      (1 / (2 * Real.pi) : ℂ)
  have hac : volume.restrict K.rect ≪ volume.restrict halfPlane :=
    (Measure.restrict_mono_ae (rect_ae_le_halfPlane hK)).absolutelyContinuous
  refine (h.mono_ac hac).congr (Filter.Eventually.of_forall fun p => ?_)
  simp only [labelVel, modeVel, modeAverage, Coercive.Internal.ModeRotation.expFactor, zero_add]

theorem weighted_sq_integrableOn {K : CellBox} {g : ℝ × ℝ → ℂ}
    (hg : AEStronglyMeasurable g (volume.restrict K.rect)) {B : ℝ} (hB : ∀ p, ‖g p‖ ≤ B) :
    IntegrableOn (fun p => p.1 * ‖g p‖ ^ 2) K.rect := by
  refine Integrable.mono' (integrableOn_rect_of_continuous (K := K)
    (g := fun p : ℝ × ℝ => |p.1| * B ^ 2) (by fun_prop)) ?_ ?_
  · exact continuous_fst.aestronglyMeasurable.mul (hg.norm.pow 2)
  · refine Filter.Eventually.of_forall fun p => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ‖g p‖ ^ 2)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hB p) 2) (abs_nonneg _)

section Main

variable {k : ℕ} {C : Type} {nE nM : ℕ} (D : CellLayerData k C nE nM) (R : CellCalculusEntry D)

/-- The function `∑_l κ_l (labelVel of the actuator - labelVel of the model)` for labels in
`actuatorRows`, and zero for the other labels. -/
def actDiff (A : AssemblyEntry D R) (K : Fin D.mesh.count) (κ : Fin k → ℝ) (ℓ : ℤ × ℤ) (p : ℝ × ℝ) (c : Fin 3) : ℂ :=
  if ℓ ∈ (A.blocks K).actuatorRows then ∑ l, (κ l : ℂ) *
    (labelVel D.azimuthOrder ℓ (D.cert.actuator l) p c
      - labelVel D.azimuthOrder ℓ ((A.blocks K).actuatorModel (l : ℕ)) p c)
  else 0

/-- If the rows outside `actuatorRows` agree for the actuators and their models, the actuator piece
of a row is the moment of `actDiff` against its test. This holds on a valid cell box when the modes
`labelVel` of the actuators and of the models are measurable on the rectangle and square integrable
there with the weight `r`. The moment is the integral over the rectangle of `r ∑ c, actDiff D R A K
κ ((A.blocks K).rowLabel i) p c * conj (rowTestValue D K (A.blocks K) i p c)`. -/
theorem piece_eq (A : AssemblyEntry D R) (K : Fin D.mesh.count) (hK : IsCellBox (D.mesh.box K)) (κ : Fin k → ℝ)
    (hoff : ∀ i, (A.blocks K).rowLabel i ∉ (A.blocks K).actuatorRows → ∀ l,
      actuatorRow D K ((A.blocks K).rowLabel i) (rowTestPoly D K (A.blocks K) i) (D.cert.actuator l)
        = actuatorRow D K ((A.blocks K).rowLabel i) (rowTestPoly D K (A.blocks K) i)
          ((A.blocks K).actuatorModel (l : ℕ)))
    (hAm : ∀ (l : Fin k) ℓ c, AEStronglyMeasurable (fun p => labelVel D.azimuthOrder ℓ (D.cert.actuator l) p c)
      (volume.restrict (D.mesh.box K).rect))
    (hAi : ∀ (l : Fin k) ℓ c, IntegrableOn
      (fun p => p.1 * ‖labelVel D.azimuthOrder ℓ (D.cert.actuator l) p c‖ ^ 2) (D.mesh.box K).rect)
    (hMm : ∀ (l : Fin k) ℓ c, AEStronglyMeasurable
      (fun p => labelVel D.azimuthOrder ℓ ((A.blocks K).actuatorModel (l : ℕ)) p c)
      (volume.restrict (D.mesh.box K).rect))
    (hMi : ∀ (l : Fin k) ℓ c, IntegrableOn
      (fun p => p.1 * ‖labelVel D.azimuthOrder ℓ ((A.blocks K).actuatorModel (l : ℕ)) p c‖ ^ 2) (D.mesh.box K).rect)
    (i : Fin (A.blocks K).rowCount) :
    actuatorPiece D K (A.blocks K) κ i = ∫ p in (D.mesh.box K).rect, (p.1 : ℂ) *
      ∑ c, actDiff D R A K κ ((A.blocks K).rowLabel i) p c * (starRingEnd ℂ) (rowTestValue D K (A.blocks K) i p c) := by
  classical
  by_cases hrow : (A.blocks K).rowLabel i ∈ (A.blocks K).actuatorRows
  · have hint : ∀ b : ℝ → Space → Space,
        (∀ c, AEStronglyMeasurable (fun p => labelVel D.azimuthOrder ((A.blocks K).rowLabel i) b p c)
          (volume.restrict (D.mesh.box K).rect)) →
        (∀ c, IntegrableOn (fun p => p.1 * ‖labelVel D.azimuthOrder ((A.blocks K).rowLabel i) b p c‖ ^ 2)
          (D.mesh.box K).rect) →
        ∀ c, Integrable (fun p : ℝ × ℝ => (p.1 : ℂ) * (labelVel D.azimuthOrder ((A.blocks K).rowLabel i) b p c
          * (starRingEnd ℂ) (rowTestValue D K (A.blocks K) i p c))) (volume.restrict (D.mesh.box K).rect) :=
      fun b hm hi c => integrable_weight_mul_conj (w := fun p : ℝ × ℝ => p.1) (ae_rect_first_nonneg hK)
        continuous_fst.aestronglyMeasurable (hm c) (rowTestValue_continuous D K (A.blocks K) i c).aestronglyMeasurable
        (hi c) (integrableOn_rect_of_continuous
          (continuous_fst.mul ((rowTestValue_continuous D K (A.blocks K) i c).norm.pow 2)))
    have eRow : ∀ b : ℝ → Space → Space,
        (∀ c, Integrable (fun p : ℝ × ℝ => (p.1 : ℂ) * (labelVel D.azimuthOrder ((A.blocks K).rowLabel i) b p c
          * (starRingEnd ℂ) (rowTestValue D K (A.blocks K) i p c))) (volume.restrict (D.mesh.box K).rect)) →
        actuatorRow D K ((A.blocks K).rowLabel i) (rowTestPoly D K (A.blocks K) i) b
          = ∑ c, ∫ p in (D.mesh.box K).rect, (p.1 : ℂ) * (labelVel D.azimuthOrder ((A.blocks K).rowLabel i) b p c
            * (starRingEnd ℂ) (rowTestValue D K (A.blocks K) i p c)) := by
      intro b hb
      rw [← integral_finsetSum _ (fun c _ => hb c)]
      unfold actuatorRow
      refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
      simp only [Finset.mul_sum, rowTestValue]
    have hX : ∀ (l : Fin k) c, Integrable (fun p : ℝ × ℝ => (p.1 : ℂ) *
        (labelVel D.azimuthOrder ((A.blocks K).rowLabel i) (D.cert.actuator l) p c
          * (starRingEnd ℂ) (rowTestValue D K (A.blocks K) i p c))) (volume.restrict (D.mesh.box K).rect) :=
      fun l => hint _ (hAm l _) (hAi l _)
    have hY : ∀ (l : Fin k) c, Integrable (fun p : ℝ × ℝ => (p.1 : ℂ) *
        (labelVel D.azimuthOrder ((A.blocks K).rowLabel i) ((A.blocks K).actuatorModel (l : ℕ)) p c
          * (starRingEnd ℂ) (rowTestValue D K (A.blocks K) i p c))) (volume.restrict (D.mesh.box K).rect) :=
      fun l => hint _ (hMm l _) (hMi l _)
    calc actuatorPiece D K (A.blocks K) κ i
        = ∑ l, ∑ c, ∫ p in (D.mesh.box K).rect, (κ l : ℂ) *
            ((p.1 : ℂ) * (labelVel D.azimuthOrder ((A.blocks K).rowLabel i) (D.cert.actuator l) p c
                * (starRingEnd ℂ) (rowTestValue D K (A.blocks K) i p c))
              - (p.1 : ℂ) * (labelVel D.azimuthOrder ((A.blocks K).rowLabel i) ((A.blocks K).actuatorModel (l : ℕ)) p c
                * (starRingEnd ℂ) (rowTestValue D K (A.blocks K) i p c))) := by
          simp only [actuatorPiece]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [eRow _ (hX l), eRow _ (hY l), ← Finset.sum_sub_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [integral_const_mul, integral_sub (hX l c) (hY l c)]
      _ = ∫ p in (D.mesh.box K).rect, ∑ l, ∑ c, (κ l : ℂ) *
            ((p.1 : ℂ) * (labelVel D.azimuthOrder ((A.blocks K).rowLabel i) (D.cert.actuator l) p c
                * (starRingEnd ℂ) (rowTestValue D K (A.blocks K) i p c))
              - (p.1 : ℂ) * (labelVel D.azimuthOrder ((A.blocks K).rowLabel i) ((A.blocks K).actuatorModel (l : ℕ)) p c
                * (starRingEnd ℂ) (rowTestValue D K (A.blocks K) i p c))) := by
          have hZ : ∀ (l : Fin k) c, Integrable (fun p : ℝ × ℝ => (κ l : ℂ) *
              ((p.1 : ℂ) * (labelVel D.azimuthOrder ((A.blocks K).rowLabel i) (D.cert.actuator l) p c
                  * (starRingEnd ℂ) (rowTestValue D K (A.blocks K) i p c))
                - (p.1 : ℂ) * (labelVel D.azimuthOrder ((A.blocks K).rowLabel i) ((A.blocks K).actuatorModel (l : ℕ)) p c
                  * (starRingEnd ℂ) (rowTestValue D K (A.blocks K) i p c)))) (volume.restrict (D.mesh.box K).rect) :=
            fun l c => ((hX l c).sub (hY l c)).const_mul _
          rw [integral_finsetSum]
          · refine Finset.sum_congr rfl fun l _ => ?_
            rw [integral_finsetSum]
            intro c _
            exact hZ l c
          · intro l _
            exact integrable_finsetSum _ fun c _ => hZ l c
      _ = _ := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
          simp only [actDiff, ite_eq_left hrow]
          rw [Finset.mul_sum, Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ => ?_
          ring
  · have h0 : actuatorPiece D K (A.blocks K) κ i = 0 := by
      simp only [actuatorPiece]
      refine Finset.sum_eq_zero fun l _ => ?_
      rw [hoff i hrow l, sub_self, mul_zero]
    have h1 : ∀ p : ℝ × ℝ, (p.1 : ℂ) * ∑ c, actDiff D R A K κ ((A.blocks K).rowLabel i) p c
        * (starRingEnd ℂ) (rowTestValue D K (A.blocks K) i p c) = 0 := fun p => by
      simp [actDiff, hrow]
    rw [h0]
    simp only [h1, integral_zero]

/-- `r ∑_c |actDiff_c|² ≤ (∑ κ_l²) r ∑_l ∑_c |d_lc|²` for `r = p.1 ≥ 0`. Here `d_lc` is the
component `c` of `labelVel` of the actuator `l` minus `labelVel` of its model, at the label `ℓ` and
the point `p`. -/
theorem actDiff_weighted_le (A : AssemblyEntry D R) (K : Fin D.mesh.count) (κ : Fin k → ℝ) (ℓ : ℤ × ℤ)
    (p : ℝ × ℝ) (hp : 0 ≤ p.1) :
    p.1 * ∑ c, ‖actDiff D R A K κ ℓ p c‖ ^ 2 ≤ (∑ l, κ l ^ 2) * (p.1 * ∑ l, ∑ c,
      ‖labelVel D.azimuthOrder ℓ (D.cert.actuator l) p c
        - labelVel D.azimuthOrder ℓ ((A.blocks K).actuatorModel (l : ℕ)) p c‖ ^ 2) := by
  classical
  by_cases h : ℓ ∈ (A.blocks K).actuatorRows
  · simp only [actDiff, ite_eq_left h]
    exact sum_norm_sum_mul_sub_sq_le κ (fun l c => labelVel D.azimuthOrder ℓ (D.cert.actuator l) p c)
      (fun l c => labelVel D.azimuthOrder ℓ ((A.blocks K).actuatorModel (l : ℕ)) p c) hp
  · simp only [actDiff, ite_eq_right h, norm_zero]
    have h2 : (0 : ℝ) ≤ (∑ l, κ l ^ 2) * (p.1 * ∑ l, ∑ c,
        ‖labelVel D.azimuthOrder ℓ (D.cert.actuator l) p c
          - labelVel D.azimuthOrder ℓ ((A.blocks K).actuatorModel (l : ℕ)) p c‖ ^ 2) :=
      mul_nonneg (Finset.sum_nonneg fun l _ => sq_nonneg _)
        (mul_nonneg hp (Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun c _ => sq_nonneg _))
    simpa using h2

end Main

end ActuatorPiece

end Internal

open Breakdown.CertCell.Assembly.Internal Breakdown.CertCell.Assembly.Internal.ActuatorPiece
open CellCert.CellAnalysis CellCert.CellFormula CellCalculus

/-- The actuator piece is bounded by `actuatorCost · actuatorErr · ∑ κ_l²`
(`ActuatorPieceBoundHolds`). Under `CellStatesIn`, `AssemblyRegular`, `TrueFieldRegular`,
`RowConditions` and `RowFunctionalConditions`, for every cell tuple, this bounds the inverse
weighted square of `actuatorPiece` for the Gram matrix scaled by `actuatorCost`. The proof writes
the piece as the row moments of `actDiff` by `piece_eq`, bounds a vector of moments by weighted `L²`
norms with `scaled_rows_le`, applies the Cauchy inequality `actDiff_weighted_le`, and uses the
condition `actuator_err`. -/
theorem actuatorPieceBound_holds : ActuatorPieceBoundHolds := by
  intro k C nE nM D R A P states hstates hAR _hTF hC hF K q v G H g κ F Pg _hT
  classical
  have hK : IsCellBox (D.mesh.box K) := hC.mesh_valid.box_valid K
  -- The modes of the actuators (`hAm`, `hAi`) and of their models (`hMm`, `hMi`) are measurable and
  -- square integrable with weight `p.1` on the rectangle.
  have hAm : ∀ (l : Fin k) ℓ c, AEStronglyMeasurable
      (fun p => labelVel D.azimuthOrder ℓ (D.cert.actuator l) p c) (volume.restrict (D.mesh.box K).rect) := by
    intro l ℓ c
    obtain ⟨S, hS⟩ := hAR.field.actuators l
    exact labelVel_aesm_rect _ _ hS.measurable hK c
  have hAi : ∀ (l : Fin k) ℓ c, IntegrableOn
      (fun p => p.1 * ‖labelVel D.azimuthOrder ℓ (D.cert.actuator l) p c‖ ^ 2) (D.mesh.box K).rect := by
    intro l ℓ c
    obtain ⟨S, hS⟩ := hAR.field.actuators l
    obtain ⟨Bd, Rd, hBd⟩ := hS.bounded_support
    exact weighted_sq_integrableOn (hAm l ℓ c) (fun p => labelVel_norm_le _ _ (fun σ y => (hBd σ y).1) p c)
  have hMm : ∀ (l : Fin k) ℓ c, AEStronglyMeasurable
      (fun p => labelVel D.azimuthOrder ℓ ((A.blocks K).actuatorModel (l : ℕ)) p c)
      (volume.restrict (D.mesh.box K).rect) :=
    fun l ℓ c => (hF.actuator_model_regular K (l : ℕ) ℓ c).1
  have hMi : ∀ (l : Fin k) ℓ c, IntegrableOn
      (fun p => p.1 * ‖labelVel D.azimuthOrder ℓ ((A.blocks K).actuatorModel (l : ℕ)) p c‖ ^ 2)
      (D.mesh.box K).rect :=
    fun l ℓ c => (hF.actuator_model_regular K (l : ℕ) ℓ c).2
  have hcost : 0 < (A.blocks K).actuatorCost := (hF.actuator_pos K).1
  have hfm0 : ∀ ℓ a, AEStronglyMeasurable (fun p => actDiff D R A K κ ℓ p a)
      (volume.restrict (D.mesh.box K).rect) := by
    intro ℓ a
    by_cases h : ℓ ∈ (A.blocks K).actuatorRows
    · simp only [actDiff, ite_eq_left h]
      exact Finset.aestronglyMeasurable_fun_sum _ fun l _ =>
        aestronglyMeasurable_const.mul ((hAm l ℓ a).sub (hMm l ℓ a))
    · simp only [actDiff, ite_eq_right h]
      exact aestronglyMeasurable_const
  -- The sum over `l` and `c` of the squared differences between the modes of actuator and model,
  -- times `p.1`, is integrable (`hdiff`).
  have hdom : ∀ ℓ, Integrable (fun p : ℝ × ℝ => ∑ l, ∑ c,
      (2 * (p.1 * ‖labelVel D.azimuthOrder ℓ (D.cert.actuator l) p c‖ ^ 2)
        + 2 * (p.1 * ‖labelVel D.azimuthOrder ℓ ((A.blocks K).actuatorModel (l : ℕ)) p c‖ ^ 2)))
      (volume.restrict (D.mesh.box K).rect) :=
    fun ℓ => integrable_finsetSum _ fun l _ => integrable_finsetSum _ fun c _ =>
      ((hAi l ℓ c).const_mul 2).add ((hMi l ℓ c).const_mul 2)
  have hdiff : ∀ ℓ, Integrable (fun p : ℝ × ℝ => p.1 * ∑ l, ∑ c,
      ‖labelVel D.azimuthOrder ℓ (D.cert.actuator l) p c
        - labelVel D.azimuthOrder ℓ ((A.blocks K).actuatorModel (l : ℕ)) p c‖ ^ 2)
      (volume.restrict (D.mesh.box K).rect) := by
    intro ℓ
    refine Integrable.mono' (hdom ℓ) ?_ ?_
    · exact continuous_fst.aestronglyMeasurable.mul (Finset.aestronglyMeasurable_fun_sum _ fun l _ =>
        Finset.aestronglyMeasurable_fun_sum _ fun c _ => ((hAm l ℓ c).sub (hMm l ℓ c)).norm.pow 2)
    · filter_upwards [ae_rect_first_nonneg hK] with p hp
      rw [Real.norm_of_nonneg (mul_nonneg hp
        (Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun c _ => sq_nonneg _))]
      exact mul_sum_sum_norm_sub_sq_le (fun l c => labelVel D.azimuthOrder ℓ (D.cert.actuator l) p c)
        (fun l c => labelVel D.azimuthOrder ℓ ((A.blocks K).actuatorModel (l : ℕ)) p c) hp
  -- So `p.1 * ‖actDiff D R A K κ ℓ p a‖ ^ 2` is integrable on the rectangle, by the pointwise bound
  -- `actDiff_weighted_le`.
  have hfi : ∀ ℓ ∈ D.mesh.tested K, ∀ a, IntegrableOn (fun p => p.1 * ‖actDiff D R A K κ ℓ p a‖ ^ 2)
      (D.mesh.box K).rect := by
    intro ℓ _ a
    refine Integrable.mono' ((hdiff ℓ).const_mul (∑ l, κ l ^ 2)) ?_ ?_
    · exact continuous_fst.aestronglyMeasurable.mul ((hfm0 ℓ a).norm.pow 2)
    · filter_upwards [ae_rect_first_nonneg hK] with p hp
      rw [Real.norm_of_nonneg (mul_nonneg hp (sq_nonneg _))]
      have h1 : ‖actDiff D R A K κ ℓ p a‖ ^ 2 ≤ ∑ c, ‖actDiff D R A K κ ℓ p c‖ ^ 2 :=
        Finset.single_le_sum (fun c _ => sq_nonneg ‖actDiff D R A K κ ℓ p c‖) (Finset.mem_univ a)
      exact (mul_le_mul_of_nonneg_left h1 hp).trans (actDiff_weighted_le D R A K κ ℓ p hp)
  -- By `piece_eq` the piece is the vector of row moments of `actDiff`, so `scaled_rows_le` bounds
  -- the left side by weighted square integrals of `actDiff`.
  have hpiece := piece_eq D R A K hK κ (hF.actuator_off_rows K) hAm hAi hMm hMi
  have hb := scaled_rows_le D R A hC K (fun _ => (A.blocks K).actuatorCost) (fun _ _ => hcost)
    (actDiff D R A K κ) (fun ℓ _ => hfm0 ℓ) hfi (actuatorPiece D K (A.blocks K) κ) hpiece
  refine hb.trans ?_
  -- The integral of `p.1 * ∑ a, ‖actDiff D R A K κ ℓ p a‖ ^ 2` is zero for a label outside
  -- `actuatorRows`.
  have hI0 : ∀ ℓ, ℓ ∉ (A.blocks K).actuatorRows →
      ∫ p in (D.mesh.box K).rect, p.1 * ∑ a, ‖actDiff D R A K κ ℓ p a‖ ^ 2 = 0 := by
    intro ℓ h
    simp [actDiff, h]
  -- For every label it is at most `∑ l, κ l ^ 2` times the weighted integral of the squared
  -- differences of the modes (`actDiff_weighted_le`).
  have hIJ : ∀ ℓ, ∫ p in (D.mesh.box K).rect, p.1 * ∑ a, ‖actDiff D R A K κ ℓ p a‖ ^ 2
      ≤ (∑ l, κ l ^ 2) * ∫ p in (D.mesh.box K).rect, p.1 * ∑ l, ∑ c,
        ‖labelVel D.azimuthOrder ℓ (D.cert.actuator l) p c
          - labelVel D.azimuthOrder ℓ ((A.blocks K).actuatorModel (l : ℕ)) p c‖ ^ 2 := by
    intro ℓ
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg ?_ ((hdiff ℓ).const_mul _) ?_
    · filter_upwards [ae_rect_first_nonneg hK] with p hp
      exact mul_nonneg hp (Finset.sum_nonneg fun c _ => sq_nonneg _)
    · filter_upwards [ae_rect_first_nonneg hK] with p hp
      exact actDiff_weighted_le D R A K κ ℓ p hp
  have hJ0 : ∀ ℓ, 0 ≤ ∫ p in (D.mesh.box K).rect, p.1 * ∑ l, ∑ c,
      ‖labelVel D.azimuthOrder ℓ (D.cert.actuator l) p c
        - labelVel D.azimuthOrder ℓ ((A.blocks K).actuatorModel (l : ℕ)) p c‖ ^ 2 := by
    intro ℓ
    refine setIntegral_nonneg (CellCert.CellAnalysis.rect_meas _) fun p hp => ?_
    exact mul_nonneg (CellCert.CellAnalysis.fst_nonneg _ hK hp)
      (Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun c _ => sq_nonneg _)
  have hk0 : 0 ≤ ∑ l, κ l ^ 2 := Finset.sum_nonneg fun l _ => sq_nonneg _
  -- The chain: only labels in `actuatorRows` contribute, the constants come out, and the condition
  -- `actuator_err` bounds the rest by `actuatorErr`.
  calc ∑ ℓ ∈ D.mesh.tested K, (A.blocks K).actuatorCost
        * ∫ p in (D.mesh.box K).rect, p.1 * ∑ a, ‖actDiff D R A K κ ℓ p a‖ ^ 2
      ≤ ∑ ℓ ∈ (D.mesh.tested K).filter (fun ℓ => ℓ ∈ (A.blocks K).actuatorRows),
          (A.blocks K).actuatorCost * ((∑ l, κ l ^ 2) * ∫ p in (D.mesh.box K).rect, p.1 * ∑ l, ∑ c,
            ‖labelVel D.azimuthOrder ℓ (D.cert.actuator l) p c
              - labelVel D.azimuthOrder ℓ ((A.blocks K).actuatorModel (l : ℕ)) p c‖ ^ 2) := by
        rw [Finset.sum_filter]
        refine Finset.sum_le_sum fun ℓ _ => ?_
        split_ifs with h
        · exact mul_le_mul_of_nonneg_left (hIJ ℓ) hcost.le
        · rw [hI0 ℓ h, mul_zero]
    _ ≤ ∑ ℓ ∈ (A.blocks K).actuatorRows,
          (A.blocks K).actuatorCost * ((∑ l, κ l ^ 2) * ∫ p in (D.mesh.box K).rect, p.1 * ∑ l, ∑ c,
            ‖labelVel D.azimuthOrder ℓ (D.cert.actuator l) p c
              - labelVel D.azimuthOrder ℓ ((A.blocks K).actuatorModel (l : ℕ)) p c‖ ^ 2) :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun ℓ hℓ => (Finset.mem_filter.1 hℓ).2)
          (fun ℓ _ _ => mul_nonneg hcost.le (mul_nonneg hk0 (hJ0 ℓ)))
    _ = (A.blocks K).actuatorCost * (∑ l, κ l ^ 2) * ∑ ℓ ∈ (A.blocks K).actuatorRows,
          ∫ p in (D.mesh.box K).rect, p.1 * ∑ l, ∑ c,
            ‖labelVel D.azimuthOrder ℓ (D.cert.actuator l) p c
              - labelVel D.azimuthOrder ℓ ((A.blocks K).actuatorModel (l : ℕ)) p c‖ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ℓ _ => ?_
        ring
    _ ≤ (A.blocks K).actuatorCost * (∑ l, κ l ^ 2) * (A.blocks K).actuatorErr :=
        mul_le_mul_of_nonneg_left (hF.actuator_err K) (mul_nonneg hcost.le hk0)
    _ = (A.blocks K).actuatorCost * (A.blocks K).actuatorErr * ∑ l, κ l ^ 2 := by ring

end Assembly

end CertCell

end Breakdown
