/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.AssemblyRowExpansionRestFrame
public import NavierStokes.Unforced.Cert.CoerciveSmoothMuWave
public import NavierStokes.Unforced.CertCell.StatementDefsLemmas.Core
import PDE.Analysis.Complex.Numbers

/-!
# Proof: a polynomial field in the rotating frame is a trigonometric polynomial

On the orbit of almost every point of a cell, the model field read in the rotating frame is the sum
over the labels of the cell of the phase of the label times its plane value.
`Breakdown.CertCell.Assembly.Internal.vecFieldFrame` proves this, the proposition
`VecFieldFrameStatement`, for every valid mesh and every field closed under conjugation. The step at
one point is `Breakdown.CertCell.Assembly.Internal.VecFrame.field_in_frame`, for a point with
`r > 0` that lies in the rectangle of one cell only.
`Breakdown.CertCell.Assembly.errorPieceBound_holds` of
`NavierStokes.Unforced.CertCell.AssemblyRowExpansionRestError` uses the theorem.

## Motivation

This module proves the statement of the previous one: on the orbit of almost every point of a
cell the model field, read in the rotating frame, is the sum over the labels of the cell of
the phase of the label times its plane value. The bound of the error piece uses it. It serves
the cell calculus of the chain from a cell system (question `unforced`): the row moment
expansion.

## The idea

The point `rot_φ (r, 0, z)` has the coordinates `(r cos φ, r sin φ, z)`. It lies in the solid
of a cell exactly if `(r, z)` lies in the rectangle, its point of the half plane is `(r, z)`
again, and its angle has the cosine and sine of `φ`. So for a point that lies in the
rectangle of one cell only, with `r > 0`, the field at the rotated point is the sum over the
labels of the real parts of phase times plane value, in the frame rotated by `φ`. Almost
every point of a cell of a valid mesh is of this kind. If the field is closed under
conjugation, the labels come in pairs `α`, `-α` with conjugate values, and the sum of the
real parts is the sum of the complex terms.

## Main results

* **all** `Breakdown.CertCell.Assembly.Internal.vecFieldFrame`: the proposition
  `VecFieldFrameStatement`.
* **all** `Breakdown.CertCell.Assembly.Internal.VecFrame.field_in_frame`: for a point `p`
  with `r > 0`, `z ≥ 0` that lies in the rectangle of the cell `K` and of no other cell,
  `fibVel (F.field) (planePoint p) τ φ a = ∑_ι Re(labelPhase ι τ φ · planeValue ι a p)` over
  the labels of `K`.
* **general lemma** `Breakdown.CertCell.Assembly.Internal.VecFrame.value_neg`,
  `Breakdown.CertCell.phase_neg` (in `NavierStokes.Unforced.CertCell.StatementDefsLemmas.Core`): for
  a field closed under conjugation the plane value at `-ι` is the conjugate of the value at `ι`, and
  the phase of `-ι` is the conjugate of the phase of `ι`.

And 4 further lemmas on the coordinates of a rotated point and on components in a rotated
frame.

## Relations

`Breakdown.CertCell.Assembly.Internal.VecFieldFrameStatement` is stated in
`NavierStokes.Unforced.CertCell.AssemblyRowExpansionRestFrame`. The module imports
`NavierStokes.Unforced.Cert.CoerciveSmoothMuWave`.
`Breakdown.CertCell.Assembly.errorPieceBound_holds` of
`NavierStokes.Unforced.CertCell.AssemblyRowExpansionRestError` uses `vecFieldFrame`.

The module uses the shared lemmas `Breakdown.CertCell.rotPlane_mem_solid`,
`Breakdown.CertCell.rotPlane_angle`, `Breakdown.CertCell.rot_plane_back`,
`Breakdown.CertCell.unit_of_angle` and `Breakdown.CertCell.phase_of_angle` of
`NavierStokes.Unforced.CertCell.StatementDefsLemmas.Core`.

## What stays open

Nothing: the statement is proved for every valid mesh and every field closed under
conjugation.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory

noncomputable section

namespace Breakdown

namespace CertCell

namespace Assembly

namespace Internal

namespace VecFrame

open CellCert.CellAnalysis Bridge.Internal.MeanStretch Coercive.Internal.ModeRotation
  Coercive.StretchInternal Coercive.RotationInternal

theorem frame_comps (φ : ℝ) (x : Fin 3 → ℝ) (a : Fin 3) :
    axialRot (-φ) (∑ b : Fin 3, x b • axialRot φ (unitVector b)) a = x a := by
  have e : ∀ z, axialRot (-φ) z = axialRotEquiv (-φ) z := fun _ => rfl
  rw [e]
  simp only [map_sum, map_smul]
  simp only [← e, axialRot_neg_self]
  simp [unitVector, Fin.sum_univ_three]
  fin_cases a <;> simp

theorem value_neg {count : ℕ} (F : CellVecField count) (box : Fin count → CellBox)
    (hF : F.IsConjugateClosed box) (K : Fin count) (ι : ℤ × ℤ) (a : Fin 3) (p : ℝ × ℝ) :
    F.planeValue box K (-ι) a p = starRingEnd ℂ (F.planeValue box K ι a p) := by
  have hflip : labelFlip (-ι) = -labelFlip ι := by
    simp only [labelFlip, Prod.fst_neg, Prod.snd_neg, Prod.neg_mk, neg_neg]
    congr 1
    ring
  unfold CellVecField.planeValue labelValueAt
  split_ifs with h
  · exact hF.2 K ι a p
  · rw [hflip, hF.2 K (labelFlip ι) a, map_mul, Complex.conj_ofReal]

/-- At a point `p = (r, z)` with `r > 0`, `z ≥ 0` in the rectangle of the cell `K` and of no other
cell, the field of `F` is a sum over the labels of `K`. Precisely, `fibVel (F.field M.box m)
(planePoint p) τ φ a = ∑ ι ∈ F.labels K, Re (labelPhase m ι τ φ * F.planeValue M.box K ι a p)` for
all `τ`, `φ`, `a`. -/
theorem field_in_frame {M : CellMesh} (F : CellVecField M.count) (m : ℕ) (K : Fin M.count)
    (p : ℝ × ℝ) (hK : p ∈ (M.box K).rect) (h1 : 0 < p.1) (h2 : 0 ≤ p.2)
    (hL : ∀ L, L ≠ K → p ∉ (M.box L).rect) (τ φ : ℝ) (a : Fin 3) :
    fibVel (F.field M.box m) (planePoint p) τ φ a
      = ∑ ι ∈ F.labels K, (labelPhase m ι τ φ * F.planeValue M.box K ι a p).re := by
  set x := axialRot φ (planePoint p) with hx
  obtain ⟨hc, hs⟩ := rotPlane_angle φ p h1
  have hU := unit_of_angle _ _ hc hs
  have hP := rot_plane_back φ p h1.le
  have hval : F.field M.box m τ x = ∑ b : Fin 3, (∑ ι ∈ F.labels K,
      (labelPhase m ι τ φ * F.planeValue M.box K ι b p).re) • axialRot φ (unitVector b) := by
    unfold CellVecField.field
    rw [Finset.sum_eq_single K]
    · rw [Set.indicator_of_mem ((rotPlane_mem_solid _ φ p h1.le h2).2 hK), Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun ι _ => ?_
      rw [hU, hP, phase_of_angle m ι τ _ φ hc hs]
    · intro L _ hLK
      exact Set.indicator_of_notMem (fun h => hL L hLK ((rotPlane_mem_solid _ φ p h1.le h2).1 h)) _
    · intro h
      exact absurd (Finset.mem_univ K) h
  unfold fibVel
  rw [← hx, hval, frame_comps]

end VecFrame

open CellCert.CellAnalysis Bridge.Internal.MeanStretch Coercive.Internal.ModeRotation
  Coercive.StretchInternal in
/-- The proposition `VecFieldFrameStatement`. For a valid cell mesh `M`, a field `F` with
`F.IsConjugateClosed M.box` and almost every `p` of the rectangle of a cell `K`, `fibVel (F.field
M.box m) (planePoint p) τ φ a = ∑ α ∈ F.labels K, labelPhase m α τ φ * F.planeValue M.box K α a p`
for all `τ`, `φ`, `a`. -/
theorem vecFieldFrame : VecFieldFrameStatement := by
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
  intro τ φ a
  have h1 : 0 < p.1 := lt_of_le_of_ne (hbox.r_order.1.trans hpK.1.1) (Ne.symm hp0)
  have h2 : 0 ≤ p.2 := hbox.z_order.1.trans hpK.2.1
  rw [VecFrame.field_in_frame F m K p hpK h1 h2 hpL τ φ a]
  exact ofReal_sum_re_eq_sum_of_conj (F.labels K) (fun ι hι => (hF.1 K ι hι).1) _ (fun ι => by
    rw [phase_neg, VecFrame.value_neg F M.box hF, map_mul])

end Internal

end Assembly

end CertCell

end Breakdown
