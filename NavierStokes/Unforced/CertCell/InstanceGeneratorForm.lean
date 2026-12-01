/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.InstanceStatements
public import NavierStokes.Unforced.CertCell.StatementDefsLemmas.Core
public import NavierStokes.Unforced.FracCell.StatementDefsLemmas.CellAnalysis

/-!
# The generator field of a row, written out point by point

Modules that compute pairings with a generator field of a row need its value at a point in closed
form. `Breakdown.CertCell.Instance.generatorField_eq` gives it: `R.generatorField M.box m a σ y` is
the indicator of the solid of the cell of the row `a` applied to a sum over the frame components of
the real part of a phase times an amplitude, times the frame vector. The phase is that of the label
of the row for `y₃ ≥ 0` and of the flipped label below.
`NavierStokes.Unforced.CertCell.InstanceMoments` and
`NavierStokes.Unforced.CertCell.InstanceNormIdentity` use it.

## Motivation

The row fields of the extended certificate are combinations of generator fields. A generator
is defined through a general construction (a vector field given by polynomials on the cells
of a mesh). The modules that compute pairings with a generator need its value at a point in
closed form. This module gives it. It serves the instance part of the cell layer (question
`unforced`).

## The idea

A row `a` has a cell `K`, a label `ι`, a test polynomial `φ` with three components and a
factor `rowPartFactor` equal to `1` or `-i`. The solid of the cell is the set of points
`y` with `(√(y₁² + y₂²), |y₃|)` in the rectangle of `K`. At a point `y` of the solid with
cylindrical coordinates `(r, θ, z)` the generator is the sum over the frame components `c` of
the real part of a phase times an amplitude, times the frame vector `e_c(θ)`. In the upper
half `z ≥ 0` the phase is that of the label `ι` and the amplitude is the factor times
`φ_c(r, z)`. In the lower half the phase is that of the flipped label `labelFlip ι` and the
amplitude is `frameSign c` times the factor times `φ_c(r, -z)`. Outside the solid the field
is zero. The proof unfolds the definition: the generator has the two labels `ι` and
`labelFlip ι`, and only the first carries a polynomial.

## Main results

* **all** `Breakdown.CertCell.Instance.generatorField_eq`: for every mesh `M`, row values
  `R`, azimuthal order `m`, row `a`, time `σ` and point `y`, the value
  `R.generatorField M.box m a σ y` is the indicator of the solid of the cell of `a` applied to
  the sum described above.

The 5 other declarations are private: `labelFlip` is an involution, the evaluation of the zero
polynomial and of a scaled polynomial, and the plane value of the generator.

* **general lemma** `Breakdown.CertCell.generator_measurable`, in the last section of the file:
  basic facts that several modules use. Each has its own docstring.

## Relations

`Breakdown.CertCell.RowValues.generatorField` and the fields of
`Breakdown.CertCell.CellVecField` are defined in
`NavierStokes.Unforced.CertCell.StatementDefs`. The theorem is used in
`NavierStokes.Unforced.CertCell.InstanceMomentUpper`,
`NavierStokes.Unforced.CertCell.InstanceMomentLower`,
`NavierStokes.Unforced.CertCell.InstanceMoments`,
`NavierStokes.Unforced.CertCell.InstanceNormIdentity` and
`NavierStokes.Unforced.CertCell.InstancePairingFormula`.

## What stays open

Nothing: the identity holds for all row values, with no condition on them.
-/

@[expose] public section

noncomputable section

namespace Breakdown

namespace CertCell

namespace Instance

open CellCert.CellAnalysis (CellBox)

private theorem labelFlip_eq_iff (ι κ : ℤ × ℤ) : labelFlip ι = κ ↔ ι = labelFlip κ := by
  constructor
  · rintro rfl
    rw [labelFlip_labelFlip]
  · rintro rfl
    rw [labelFlip_labelFlip]

private theorem cellPoly_eval_zero (K : CellBox) (p : ℝ × ℝ) : CellPoly.zero.eval K p = 0 := by
  simp [CellPoly.eval, CellPoly.zero]

private theorem cellPoly_eval_scale (K : CellBox) (c : ℂ) (P : CellPoly) (p : ℝ × ℝ) :
    (P.scale c).eval K p = c * P.eval K p := by
  simp only [CellPoly.eval, CellPoly.scale, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private theorem generator_planeValue {count rowCount : ℕ} (R : RowValues count rowCount)
    (box : Fin count → CellBox) (a : Fin rowCount) (ι : ℤ × ℤ) (c : Fin 3) (p : ℝ × ℝ) :
    (R.generator a).planeValue box (R.cellOf a) ι c p =
      if 0 ≤ p.2 then
        (if ι = R.labelOf a then rowPartFactor (R.realPart a) * R.testValue box a c p else 0)
      else
        (if ι = labelFlip (R.labelOf a) then
          (frameSign c : ℂ) * rowPartFactor (R.realPart a) * R.testValue box a c (p.1, -p.2)
        else 0) := by
  unfold CellVecField.planeValue labelValueAt
  by_cases hp : 0 ≤ p.2
  · rw [ite_eq_left hp, ite_eq_left hp]
    by_cases hι : ι = R.labelOf a
    · subst hι
      rw [ite_eq_left rfl]
      simp only [RowValues.generator, and_self, ite_true]
      rw [cellPoly_eval_scale]
      rfl
    · rw [ite_eq_right hι]
      simp only [RowValues.generator, true_and, ite_eq_right hι]
      exact cellPoly_eval_zero _ _
  · rw [ite_eq_right hp, ite_eq_right hp]
    by_cases hι : ι = labelFlip (R.labelOf a)
    · have hf : labelFlip ι = R.labelOf a := (labelFlip_eq_iff _ _).2 hι
      rw [ite_eq_left hι]
      simp only [RowValues.generator, true_and, ite_eq_left hf]
      rw [cellPoly_eval_scale, hf, mul_assoc]
      rfl
    · have hf : ¬ labelFlip ι = R.labelOf a := fun h => hι ((labelFlip_eq_iff _ _).1 h)
      rw [ite_eq_right hι]
      simp only [RowValues.generator, true_and, ite_eq_right hf]
      rw [cellPoly_eval_zero, mul_zero]

/-- The value `R.generatorField M.box m a σ y` is the indicator of the solid of the cell of the row
`a` applied to a sum over the frame components `c`. The term of `c` is the real part of
`labelPhase m ι σ (pointAngle y)` times an amplitude, times `frameUnit (pointAngle y) c`. For
`0 ≤ y 2`, `ι` is `R.labelOf a` and the amplitude is `rowPartFactor (R.realPart a) * R.testValue
M.box a c (pointPlane y)`; otherwise `ι` is the flipped label, the amplitude has the factor
`frameSign c` and the test value is taken at the reflected height. -/
theorem generatorField_eq {rowCount : ℕ} (M : CellMesh) (R : RowValues M.count rowCount) (m : ℕ) (a : Fin rowCount)
    (σ : ℝ) (y : Space) :
    R.generatorField M.box m a σ y = Set.indicator (M.box (R.cellOf a)).solid (fun y => ∑ c : Fin 3,
      (labelPhase m (if 0 ≤ y 2 then R.labelOf a else labelFlip (R.labelOf a)) σ (pointAngle y) *
        (if 0 ≤ y 2 then rowPartFactor (R.realPart a) * R.testValue M.box a c (pointPlane y)
          else (frameSign c : ℂ) * rowPartFactor (R.realPart a) *
            R.testValue M.box a c ((pointPlane y).1, -(pointPlane y).2))).re • frameUnit (pointAngle y) c) y := by
  classical
  unfold RowValues.generatorField CellVecField.field
  rw [Finset.sum_eq_single (R.cellOf a)]
  · congr 1
    funext z
    have hlab : (R.generator a).labels (R.cellOf a) = {R.labelOf a, labelFlip (R.labelOf a)} := by
      simp [RowValues.generator]
    have h2 : (pointPlane z).2 = z 2 := rfl
    rw [hlab]
    by_cases hz : 0 ≤ z 2
    · rw [Finset.sum_eq_single_of_mem (R.labelOf a) (Finset.mem_insert_self _ _)]
      · refine Finset.sum_congr rfl fun c _ => ?_
        rw [generator_planeValue, h2, ite_eq_left hz, ite_eq_left rfl, ite_eq_left hz, ite_eq_left hz]
      · intro ι _ hι
        refine Finset.sum_eq_zero fun c _ => ?_
        rw [generator_planeValue, h2, ite_eq_left hz, ite_eq_right hι, mul_zero, Complex.zero_re, zero_smul]
    · rw [Finset.sum_eq_single_of_mem (labelFlip (R.labelOf a))
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))]
      · refine Finset.sum_congr rfl fun c _ => ?_
        rw [generator_planeValue, h2, ite_eq_right hz, ite_eq_left rfl, ite_eq_right hz, ite_eq_right hz]
      · intro ι _ hι
        refine Finset.sum_eq_zero fun c _ => ?_
        rw [generator_planeValue, h2, ite_eq_right hz, ite_eq_right hι, mul_zero, Complex.zero_re, zero_smul]
  · intro K _ hK
    have hlab : (R.generator a).labels K = ∅ := by
      simp [RowValues.generator, hK]
    rw [hlab]
    simp only [Finset.sum_empty]
    exact congrFun (Set.indicator_zero (M := Space) (M.box K).solid) y
  · intro h
    exact absurd (Finset.mem_univ _) h

end Instance

end CertCell

end Breakdown

/-! ### Lemmas shared by several modules -/

namespace Breakdown.CertCell

open MeasureTheory in
/-- For a cell mesh `M`, row values `R`, a natural number `m` and a row `a`, the field
`(σ, y) ↦ R.generatorField M.box m a σ y` is measurable on `ℝ × ℝ³`. It is the indicator of a
closed solid cell times a finite sum of measurable terms, with one formula for `0 ≤ y 2` and
another for `y 2 < 0`. -/
theorem generator_measurable {rowCount : ℕ} (M : CellMesh) (R : RowValues M.count rowCount)
    (m : ℕ) (a : Fin rowCount) :
    Measurable fun z : ℝ × Breakdown.Space => R.generatorField M.box m a z.1 z.2 := by
  have hA : Measurable fun z : ℝ × Breakdown.Space => pointAngle z.2 := pointAngle_measurable.comp measurable_snd
  have hH : MeasurableSet {z : ℝ × Breakdown.Space | 0 ≤ z.2 2} :=
    measurableSet_le measurable_const ((continuous_coord 2).measurable.comp measurable_snd)
  have hS : MeasurableSet (Prod.snd ⁻¹' (M.box (R.cellOf a)).solid : Set (ℝ × Breakdown.Space)) :=
    (CellCert.CellAnalysis.solid_isClosed _).measurableSet.preimage measurable_snd
  have hP : Continuous CertCell.pointPlane := by
    unfold CertCell.pointPlane
    fun_prop
  have hphase : ∀ ι, Measurable fun z : ℝ × Breakdown.Space => labelPhase m ι z.1 (pointAngle z.2) :=
    fun ι => (labelPhase_continuous m ι).measurable.comp (measurable_fst.prodMk hA)
  have hU : ∀ c, Measurable fun z : ℝ × Breakdown.Space => R.testValue M.box a c (CertCell.pointPlane z.2) :=
    fun c => ((continuous_testValue R M.box a c).comp hP).measurable.comp measurable_snd
  have hL : ∀ c, Measurable fun z : ℝ × Breakdown.Space =>
      R.testValue M.box a c ((CertCell.pointPlane z.2).1, -(CertCell.pointPlane z.2).2) := fun c =>
    ((continuous_testValue R M.box a c).comp (hP.fst.prodMk hP.snd.neg)).measurable.comp measurable_snd
  have heq : (fun z : ℝ × Breakdown.Space => R.generatorField M.box m a z.1 z.2) =
      (Prod.snd ⁻¹' (M.box (R.cellOf a)).solid).indicator (fun z => ∑ c : Fin 3,
        (if 0 ≤ z.2 2 then
          (labelPhase m (R.labelOf a) z.1 (pointAngle z.2) *
            (rowPartFactor (R.realPart a) * R.testValue M.box a c (CertCell.pointPlane z.2))).re
        else
          (labelPhase m (labelFlip (R.labelOf a)) z.1 (pointAngle z.2) *
            ((frameSign c : ℂ) * rowPartFactor (R.realPart a) *
              R.testValue M.box a c ((CertCell.pointPlane z.2).1, -(CertCell.pointPlane z.2).2))).re) •
          frameUnit (pointAngle z.2) c) := by
    funext z
    rw [Instance.generatorField_eq]
    by_cases hz : z.2 ∈ (M.box (R.cellOf a)).solid
    · rw [Set.indicator_of_mem hz,
        Set.indicator_of_mem (show z ∈ Prod.snd ⁻¹' (M.box (R.cellOf a)).solid from hz)]
      refine Finset.sum_congr rfl fun c _ => ?_
      by_cases h0 : 0 ≤ z.2 2
      · simp only [ite_eq_left h0]
      · simp only [ite_eq_right h0]
    · rw [Set.indicator_of_notMem hz,
        Set.indicator_of_notMem (show z ∉ Prod.snd ⁻¹' (M.box (R.cellOf a)).solid from hz)]
  rw [heq]
  refine Measurable.indicator ?_ hS
  refine Finset.measurable_sum _ fun c _ => ?_
  refine Measurable.smul (M := ℝ) (Measurable.ite hH ?_ ?_) ((continuous_frameUnit c).measurable.comp hA)
  · exact Complex.measurable_re.comp ((hphase _).mul (measurable_const.mul (hU c)))
  · exact Complex.measurable_re.comp ((hphase _).mul (measurable_const.mul (hL c)))

end Breakdown.CertCell
