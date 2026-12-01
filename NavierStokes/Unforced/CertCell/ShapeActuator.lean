/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.CertCell.ShapeStatements
public import PDE.Analysis.Scalar.Inequalities

/-!
# A shape field of compact support satisfies the shape facts of an actuator

In a cell system each actuator is a shape field whose amplitudes vanish beyond a chart level, and
the instance conditions ask a list of facts of it, among them bounded support, square integrability
and two symmetries. `Breakdown.CertCell.GivenShape.actuatorShape_of` proves this list,
`ActuatorShape`, for every such field, given five properties of shape fields as hypotheses. They are
`FieldJointSmooth`, `FieldDecay`, `CompactFieldSupport`, `FieldClassInvariant` and
`FieldModeFormula`. `Breakdown.CertCell.GivenShape.shapeParts_closed` in
`NavierStokes.Unforced.CertCell.CellLayerJunctions` applies the theorem to their proofs.

## Motivation

The actuators of a certificate are auxiliary forces. In a cell system each of them is a
field defined from shape data whose amplitudes vanish beyond a chart level. The instance
conditions ask a list of properties of an actuator (`Instance.ActuatorShapeFacts`). This
module derives the list from the general properties of shape fields. It serves the cell
layer, where the given field and the actuators are explicit shapes (question `unforced`).

## The idea

A shape field is the real part of a finite sum of key vectors, one for each key. If it is
continuously differentiable jointly in time and space, has period one, satisfies
`|f| ≤ B/(1 + |y|)` and `|∇f| ≤ B/(1 + |y|)²`, and vanishes outside a ball, then it is
measurable, bounded with bounded support, and it and its gradient are square integrable
over a period. A continuously differentiable field has its derivative as weak gradient. By
the mode formula the mode of a harmonic `ξ` is the sum of the key vectors of the keys with
harmonic `ξ`, so a nonzero mode comes from a label of the data. The class invariance gives
the invariance under the shift by half a period combined with the rotation by `π/m` about
the axis, and under the flip.

## Main results

* **all** `Breakdown.CertCell.GivenShape.actuatorShape_of`: from `FieldJointSmooth`,
  `FieldDecay`, `CompactFieldSupport`, `FieldClassInvariant` and `FieldModeFormula`, the
  statement `ActuatorShape`: for valid shape parameters `P` and compact time field data `D`
  (`IsCompactTimeFieldData tb D`), the field `shapeInfoField P D` satisfies
  `Instance.ActuatorShapeFacts P.azimuthOrder (labelsOf D)`.
* **all** `Breakdown.CertCell.GivenShape.Internal.actuatorFacts_of_parts`: a field `f` with
  the properties listed in the idea, whose nonzero modes have harmonics `± labelHarmonic m ι`
  with `ι` in a finite set `S`, satisfies `Instance.ActuatorShapeFacts m S f`.
* **general lemma** `Breakdown.CertCell.GivenShape.Internal.periodLIntegral_lt_top_of_bound`: if
  `g ≤ C` everywhere and `g ≤ 0` for `|y| > R`, then `periodLIntegral g` is finite.

There are 3 further public declarations.

## Relations

The statements are defined in `NavierStokes.Unforced.CertCell.ShapeStatements`.
`actuatorShape_of` is used by `NavierStokes.Unforced.CertCell.CellLayerJunctions`; the two
lemmas are used by `NavierStokes.Unforced.CellReduction.AdjointPinCharge` and
`NavierStokes.Unforced.CellReduction.PotCell`.

The module uses the shared lemma `Breakdown.weak_smooth` of `NavierStokes.Unforced.Space.Calculus`.

## What stays open

The five properties of shape fields are hypotheses of `actuatorShape_of`; other modules of
the family prove them. That the actuators of a cell system are shape fields of compact
support is a condition of the cell system.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory

noncomputable section

namespace Breakdown

namespace CertCell

namespace GivenShape

namespace Internal

theorem partial_fderiv_eq {F : ℝ × Space → Space} (hF : ContDiff ℝ 1 F) (σ : ℝ) (y : Space) :
    fderiv ℝ (fun x : Space => F (σ, x)) y = (fderiv ℝ F (σ, y)).comp (ContinuousLinearMap.inr ℝ ℝ Space) := by
  have hd : DifferentiableAt ℝ F (σ, y) := (hF.differentiable one_ne_zero) (σ, y)
  exact (hd.hasFDerivAt.comp y (hasFDerivAt_prodMk_right σ y)).fderiv

/-- If `g ≤ C` everywhere and `g ≤ 0` for `|y| > R`, then `periodLIntegral g` is finite. -/
theorem periodLIntegral_lt_top_of_bound (g : ℝ → Space → ℝ) (C R : ℝ) (hg : ∀ σ y, g σ y ≤ C)
    (hs : ∀ σ y, R < ‖y‖ → g σ y ≤ 0) : periodLIntegral g < ⊤ := by
  unfold periodLIntegral
  have hin : ∀ σ, (∫⁻ y, ENNReal.ofReal (g σ y)) ≤
      ENNReal.ofReal C * volume (Metric.closedBall (0 : Space) R) := by
    intro σ
    calc (∫⁻ y, ENNReal.ofReal (g σ y))
        ≤ ∫⁻ y, (Metric.closedBall (0 : Space) R).indicator (fun _ => ENNReal.ofReal C) y := by
          refine lintegral_mono fun y => ?_
          by_cases hy : y ∈ Metric.closedBall (0 : Space) R
          · rw [Set.indicator_of_mem hy]
            exact ENNReal.ofReal_le_ofReal (hg σ y)
          · rw [Set.indicator_of_notMem hy]
            have hR : R < ‖y‖ := by simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hy
            simp [ENNReal.ofReal_eq_zero.2 (hs σ y hR)]
      _ = ENNReal.ofReal C * volume (Metric.closedBall (0 : Space) R) :=
          lintegral_indicator_const Metric.isClosed_closedBall.measurableSet _
  calc (∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ENNReal.ofReal (g σ y))
      ≤ ∫⁻ _ in Set.Icc (0 : ℝ) 1, ENNReal.ofReal C * volume (Metric.closedBall (0 : Space) R) :=
        lintegral_mono fun σ => hin σ
    _ = ENNReal.ofReal C * volume (Metric.closedBall (0 : Space) R) * volume (Set.Icc (0 : ℝ) 1) :=
        setLIntegral_const _ _
    _ < ⊤ := by
        refine ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_closedBall_lt_top) ?_
        simp [Real.volume_Icc]

theorem matSq_le (G : Space →L[ℝ] Space) :
    matSq G ≤ ‖G‖ ^ 2 * ∑ i : Fin 3, ‖unitVector i‖ ^ 2 := by
  unfold matSq
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (G.le_opNorm _) 2

/-- A field `f` with the following properties satisfies `Instance.ActuatorShapeFacts m S f`. It is
continuously differentiable in `(σ, y)`, has period one in time, satisfies `‖f σ y‖ ≤ B/(1 + ‖y‖)`
and `‖∇f‖ ≤ B/(1 + ‖y‖)²`, and vanishes for `‖y‖ > R`. Its nonzero modes have harmonics
`± labelHarmonic m ι` with `ι` in the finite set `S`, and it is invariant under the flip and under
the shift by half a period with the rotation by `π/m`. -/
theorem actuatorFacts_of_parts (m : ℕ) (S : Finset (ℤ × ℤ)) (f : ℝ → Space → Space)
    (hF : ContDiff ℝ 1 (fun z : ℝ × Space => f z.1 z.2)) (hper : IsTimePeriodic f) (B R : ℝ)
    (hB : ∀ σ y, ‖f σ y‖ ≤ B / (1 + ‖y‖) ∧ ‖fderiv ℝ (f σ) y‖ ≤ B / (1 + ‖y‖) ^ 2)
    (hR : ∀ σ y, R < ‖y‖ → f σ y = 0)
    (hmodes : ∀ ξ σ y, modeVel ξ f σ y ≠ 0 → ∃ ι ∈ S, labelHarmonic m ι = ξ ∨ labelHarmonic m ι = -ξ)
    (hinv : ∀ σ y, f (σ + 1 / 2) (axialRot (Real.pi / m) y) = axialRot (Real.pi / m) (f σ y) ∧
      f σ (flipPoint y) = flipPoint (f σ y)) :
    Instance.ActuatorShapeFacts m S f := by
  have hsec : ∀ σ, ContDiff ℝ 1 (f σ) := fun σ =>
    hF.comp (contDiff_const.prodMk contDiff_id)
  have hgradc : Continuous fun z : ℝ × Space => gradField f z.1 z.2 := by
    have he : (fun z : ℝ × Space => gradField f z.1 z.2) =
        fun z => (fderiv ℝ (fun z : ℝ × Space => f z.1 z.2) z).comp (ContinuousLinearMap.inr ℝ ℝ Space) := by
      funext z
      exact partial_fderiv_eq hF z.1 z.2
    rw [he]
    exact (hF.continuous_fderiv one_ne_zero).clm_comp continuous_const
  have hval : ∀ σ y, ‖f σ y‖ ≤ B := fun σ y =>
    le_of_le_div_one_add_pow (norm_nonneg _) (norm_nonneg y) 1 (by simpa using (hB σ y).1)
  have hgval : ∀ σ y, ‖gradField f σ y‖ ≤ B := fun σ y =>
    le_of_le_div_one_add_pow (norm_nonneg _) (norm_nonneg y) 2 (hB σ y).2
  have hgzero : ∀ σ y, R < ‖y‖ → gradField f σ y = 0 := by
    intro σ y hy
    have hev : f σ =ᶠ[nhds y] fun _ => 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hy] with x hx
      exact hR σ x hx
    show fderiv ℝ (f σ) y = 0
    rw [hev.fderiv_eq]
    exact fderiv_const_apply _
  refine ⟨hF.continuous.aestronglyMeasurable, hper, ⟨B, R, fun σ y => ⟨hval σ y, hR σ y⟩⟩, ?_,
    hgradc.aestronglyMeasurable, ?_, ?_, fun σ => weak_smooth (hsec σ),
    fun ξ σ y _ hne => hmodes ξ σ y hne, Filter.Eventually.of_forall fun z => hinv z.1 z.2⟩
  · refine periodLIntegral_lt_top_of_bound _ (B ^ 2) R
      (fun σ y => pow_le_pow_left₀ (norm_nonneg _) (hval σ y) 2) (fun σ y hy => ?_)
    rw [hR σ y hy, norm_zero]
    norm_num
  · intro σ y
    have he : f (σ + 1) = f σ := funext fun x => hper σ x
    show fderiv ℝ (f (σ + 1)) y = fderiv ℝ (f σ) y
    rw [he]
  · refine periodLIntegral_lt_top_of_bound _ (B ^ 2 * ∑ i : Fin 3, ‖unitVector i‖ ^ 2) R
      (fun σ y => (matSq_le _).trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (hgval σ y) 2) (Finset.sum_nonneg fun i _ => by positivity)))
      (fun σ y hy => ?_)
    rw [hgzero σ y hy]
    simp [matSq]

end Internal

open Internal

/-- If five statements on shape fields hold, then `ActuatorShape` holds. The five are
`FieldJointSmooth`, `FieldDecay`, `CompactFieldSupport`, `FieldClassInvariant` and
`FieldModeFormula`. `ActuatorShape` says that, for valid shape parameters `P` and compact time field
data `D` (`IsCompactTimeFieldData tb D`), the field `shapeInfoField P D` satisfies
`Instance.ActuatorShapeFacts P.azimuthOrder (labelsOf D)`. -/
theorem actuatorShape_of (hsmooth : FieldJointSmooth) (hdecay : FieldDecay) (hsupp : CompactFieldSupport)
    (hclass : FieldClassInvariant) (hmodes : FieldModeFormula) : ActuatorShape := by
  intro P D tb hP hD
  obtain ⟨hF, hper, -, -⟩ := hsmooth P D hP hD.field
  obtain ⟨B, hB⟩ := hdecay P D hP hD.field
  obtain ⟨R, hR⟩ := hsupp P D tb hP hD
  obtain ⟨hflip, hturn, -⟩ := hclass P D hP hD.field
  refine actuatorFacts_of_parts _ _ _ hF hper B R (fun σ y => ⟨(hB σ y).1, (hB σ y).2.1⟩) hR
    (fun ξ σ y hne => ?_) (fun σ y => ⟨hturn σ y, hflip σ y⟩)
  rw [hmodes P D hP hD.field ξ σ y] at hne
  obtain ⟨κ, hκ, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  obtain ⟨hκD, hκξ⟩ := Finset.mem_filter.1 hκ
  exact ⟨κ.label, Finset.mem_image_of_mem _ hκD, Or.inl hκξ⟩

end GivenShape

end CertCell

end Breakdown
