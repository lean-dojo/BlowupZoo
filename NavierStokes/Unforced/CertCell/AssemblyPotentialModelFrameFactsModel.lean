/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.AssemblyPotentialModelFrame
public import NavierStokes.Unforced.Cert.CoerciveSmoothMuWave
public import NavierStokes.Unforced.CertCell.StatementDefsLemmas.Core
import PDE.Analysis.Complex.Numbers

/-!
# The model field in the rotating frame is the sum of its plane values times phases

The model of the given field on a cell is built from polynomials in the half plane, one for each
label, placed in the rotating frame. `Breakdown.CertCell.Assembly.Internal.modelFieldFrame` proves
that, for a valid mesh and a matrix field `F` closed under conjugation, the frame entry `(a, b)` at
almost every point `p` of a cell is `∑_α labelPhase α τ φ · planeValue α a b p`. The sum is over the
labels of the cell, for all `τ` and `φ`, and the statement is the proposition
`ModelFieldFrameStatement`. `NavierStokes.Unforced.CertCell.AssemblyPotentialModelFrameFacts` uses
it.

## Motivation

The model of the given field on a cell is defined from polynomials in the half plane, one
for each label. The model stage needs the matrix of the model field at a time and an angle
in terms of these polynomials. This module proves that formula. It serves the cell layer
(question `unforced`), in the model stage of the potential stage.

## The idea

A matrix field of cell polynomials is defined, on the solid of each cell, as the sum over
its labels of the real part of the phase times the plane value at the point `(r, z)`, placed
in the cylindrical frame at the angle of the point. Rotate a point of the half plane over a
cell by `φ`: the radius and the height do not change, the angle becomes `φ`, and the point
stays in the solid of the cell and, almost everywhere, in no other. In the frame rotated by
`φ` the frame unit vectors become the coordinate vectors, so the frame matrix has the entries
`∑ Re(phase_α planeValue_α)`. The label set is closed under `α ↦ -α` and the plane values at
`-α` are the conjugates of those at `α`, so the sum of the real parts is the sum itself.

## Main results

* **all** `Breakdown.CertCell.Assembly.Internal.modelFieldFrame`: the proposition
  `ModelFieldFrameStatement`: for a valid mesh and a matrix field `F` of cell polynomials
  that is closed under conjugation, at almost every point `p` of a cell `K` and for all
  `τ`, `φ`, `a`, `b`, the frame entry of `F.field` at the point over `p` is
  `∑ α ∈ F.labels K, labelPhase m α τ φ * F.planeValue K α a b p`.

The 12 other declarations are private: coordinates, radius and angle of a rotated point, the
frame at an angle, and conjugation rules for phases and plane values.

## Relations

The proposition is stated in `NavierStokes.Unforced.CertCell.AssemblyPotentialModelFrame`;
the fields are `Breakdown.CertCell.CellMatField.field` and
`Breakdown.CertCell.CellMatField.planeValue` of
`NavierStokes.Unforced.CertCell.StatementDefs`. The theorem is a field of
`Breakdown.CertCell.Assembly.Internal.frameFacts`; the model stage applies it to the model
strain and the model vorticity gradient.

## What stays open

Nothing: the formula holds for every valid mesh and every matrix field that is closed under
conjugation. That the model of a cell system is closed under conjugation is a hypothesis
elsewhere.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory

noncomputable section

namespace Breakdown

namespace CertCell

namespace Assembly

namespace Internal

open CellCert.CellAnalysis Bridge.Internal.MeanStretch Coercive.Internal.ModeRotation
  Coercive.StretchInternal Coercive.RotationInternal



private theorem inner_rot_unit (φ : ℝ) (i j : Fin 3) :
    inner ℝ (axialRot φ (unitVector i)) (axialRot φ (unitVector j)) = if i = j then 1 else 0 := by
  have e : ∀ z, axialRot φ z = axialRotEquiv φ z := fun _ => rfl
  rw [e, e, LinearIsometryEquiv.inner_map_map]
  simp [unitVector, EuclideanSpace.inner_single_left]


private theorem frameMap_frame (θ φ : ℝ) (hU : ∀ a, CertCell.frameUnit θ a = axialRot φ (unitVector a))
    (x : Fin 3 → Fin 3 → ℝ) (a b : Fin 3) :
    axialRot (-φ) (CellMatField.frameMap θ x (axialRot φ (unitVector b))) a = x a b := by
  have e : ∀ z, axialRot (-φ) z = axialRotEquiv (-φ) z := fun _ => rfl
  simp only [CellMatField.frameMap, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, hU, inner_rot_unit]
  rw [e]
  simp only [map_sum, map_smul]
  simp only [← e, axialRot_neg_self]
  simp [unitVector, Fin.sum_univ_three]
  fin_cases a <;> fin_cases b <;> simp


private theorem field_frame {M : CellMesh} (F : CellMatField M.count) (m : ℕ) (K : Fin M.count)
    (p : ℝ × ℝ) (hK : p ∈ (M.box K).rect) (h1 : 0 < p.1) (h2 : 0 ≤ p.2)
    (hL : ∀ L, L ≠ K → p ∉ (M.box L).rect) (τ φ : ℝ) (a b : Fin 3) :
    fibGrad (F.field M.box m) (planePoint p) τ φ a b
      = ∑ ι ∈ F.labels K, (labelPhase m ι τ φ * F.planeValue M.box K ι a b p).re := by
  set x := axialRot φ (planePoint p) with hx
  obtain ⟨hc, hs⟩ := rotPlane_angle φ p h1
  have hU := unit_of_angle _ _ hc hs
  have hP := rot_plane_back φ p h1.le
  have hval : F.field M.box m τ x = ∑ ι ∈ F.labels K, CellMatField.frameMap (pointAngle x) (fun a b =>
      (labelPhase m ι τ (pointAngle x) * F.planeValue M.box K ι a b (pointPlane x)).re) := by
    unfold CellMatField.field
    rw [Finset.sum_eq_single K]
    · exact Set.indicator_of_mem ((rotPlane_mem_solid _ φ p h1.le h2).2 hK) _
    · intro L _ hLK
      exact Set.indicator_of_notMem (fun h => hL L hLK ((rotPlane_mem_solid _ φ p h1.le h2).1 h)) _
    · intro h
      exact absurd (Finset.mem_univ K) h
  have e : ∀ z, axialRot (-φ) z = axialRotEquiv (-φ) z := fun _ => rfl
  unfold fibGrad
  rw [← hx, hval, FunLike.coe_sum, Finset.sum_apply, e, map_sum, WithLp.ofLp_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun ι _ => ?_
  rw [← e, frameMap_frame _ _ hU, hP, phase_of_angle m ι τ _ φ hc hs]


/-- The frame entries of a matrix field `F` of cell polynomials are finite sums of phases times
plane values, for a valid mesh and `F` closed under conjugation. At almost every point `p` of a cell
`K` and for all `τ`, `φ`, `a`, `b`, `fibGrad (F.field M.box m) (planePoint p) τ φ a b = ∑ α ∈
F.labels K, labelPhase m α τ φ * F.planeValue M.box K α a b p`. This is the proposition
`ModelFieldFrameStatement`. -/
theorem modelFieldFrame : ModelFieldFrameStatement := by
  intro M F m K hM hF
  have hbox := hM.box_valid K
  have hmeas : ∀ L, MeasurableSet (M.box L).rect := fun L => measurableSet_Icc.prod measurableSet_Icc
  have hax : ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)), p.1 ≠ 0 := by
    rw [ae_iff]
    simp only [not_not]
    have e : {p : ℝ × ℝ | p.1 = 0} = {0} ×ˢ Set.univ := by
      ext
      simp
    rw [e, Measure.volume_eq_prod, Measure.prod_prod]
    simp
  have hapart : ∀ᵐ p ∂(volume.restrict (M.box K).rect), ∀ L, L ≠ K → p ∉ (M.box L).rect := by
    rw [ae_all_iff]
    intro L
    by_cases hLK : L = K
    · exact Filter.Eventually.of_forall fun p h => absurd hLK h
    · have h0 : volume.restrict (M.box K).rect (M.box L).rect = 0 := by
        rw [Measure.restrict_apply (hmeas L), Set.inter_comm]
        exact hM.boxes_apart K L (Ne.symm hLK)
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with p hp _ using hp
  filter_upwards [ae_restrict_mem (hmeas K), ae_restrict_of_ae hax, hapart] with p hpK hp0 hpL
  intro τ φ a b
  have h1 : 0 < p.1 := lt_of_le_of_ne (hbox.r_order.1.trans hpK.1.1) (Ne.symm hp0)
  have h2 : 0 ≤ p.2 := hbox.z_order.1.trans hpK.2.1
  rw [field_frame F m K p hpK h1 h2 hpL τ φ a b]
  exact ofReal_sum_re_eq_sum_of_conj (F.labels K) (fun ι hι => (hF.1 K ι hι).1) _ (fun ι => by
    rw [phase_neg, planeValue_neg F M.box hF, map_mul])

end Internal

end Assembly

end CertCell

end Breakdown
