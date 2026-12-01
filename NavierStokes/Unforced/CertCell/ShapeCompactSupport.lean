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
public import NavierStokes.Unforced.CertCell.StatementDefsLemmas.GivenShape
public import PDE.Analysis.Scalar.Discrete

/-!
# A shape field whose amplitudes vanish beyond a chart level has compact support

The chart coordinate `t = |y|/(|y| + L)` tends to one at infinity, so a shape field whose spline
amplitudes vanish from a level `tb < 1` on vanishes outside a ball.
`Breakdown.CertCell.GivenShape.compactFieldSupport_holds` proves it, as `CompactFieldSupport`: for
valid `P` and `IsCompactTimeFieldData tb D` there is `R` with `shapeInfoField P D σ y = 0` for all
`σ` and `|y| > R`. For one key the radius is `L c/(1 - c)`, with `c < 1` a mesh break from which its
splines vanish. `Breakdown.CertCell.GivenShape.shapeParts_closed` in
`NavierStokes.Unforced.CertCell.CellLayerJunctions` uses it.

## Motivation

The actuators of a cell system are fields defined from shape data whose spline amplitudes
vanish from a chart level `tb < 1` on. The instance conditions need that such a field
vanishes outside a ball. This module proves it. It serves the actuators of the cell layer
(question `unforced`).

## The idea

The chart coordinate `t = |y|/(|y| + L)` increases to one as `|y|` tends to infinity. If
every piece of the splines of a key at or beyond the level `tb` is zero, and for a key of
angular index zero the axis coefficient is zero, then the splines vanish for `t` above
some mesh break `c < 1`. The reduced components of the key vector are built from the
splines and from derivatives of products with them, and a function that vanishes on an
interval has zero derivative in its interior; so the reduced components vanish for `t > c`.
In space this is the region `|y| > L c/(1 - c)`. The field is a finite sum over keys, so
one radius works for all of them and for all times.

## Main results

* **all** `Breakdown.CertCell.GivenShape.compactFieldSupport_holds`: the proposition
  `CompactFieldSupport`. For valid shape parameters `P` and data `D` with
  `IsCompactTimeFieldData tb D` there is `R` with `shapeInfoField P D σ y = 0` for all `σ`
  and all `y` with `|y| > R`.

The module has 9 private declarations: the vanishing of a spline beyond a break, of the
reduced components of both types, and of a key vector far out.

## Relations

The proposition `Breakdown.CertCell.GivenShape.CompactFieldSupport` is defined in
`NavierStokes.Unforced.CertCell.ShapeStatements` and
`Breakdown.CertCell.GivenShape.IsCompactTimeFieldData` in
`NavierStokes.Unforced.CertCell.StatementDefs`. The theorem is used by
`NavierStokes.Unforced.CertCell.CellLayerJunctions`, where it enters
`Breakdown.CertCell.GivenShape.actuatorShape_of`.

## What stays open

Nothing: the statement holds for all compact time field data. That the actuators of a cell
system have such data is a condition of the cell system.
-/

open PDE.Analysis

@[expose] public section

noncomputable section

namespace Breakdown

namespace CertCell

namespace GivenShape

open CellCert.GivenFields (Spline cellIndex cellCount weightPoly radialScale heightDeriv heightRatio)

namespace Internal

private theorem le_cellIndex_of_le {l : List ℝ} (hs : l.Pairwise (· < ·)) {k : ℕ} (hk : k + 1 < l.length)
    {t : ℝ} (ht : l[k] ≤ t) : k ≤ cellIndex l t := by
  unfold cellIndex
  have hsub : List.Sublist ((l.drop 1).take k) (l.drop 1).dropLast := by
    rw [List.dropLast_eq_take]
    apply List.take_sublist_take_left
    simp only [List.length_drop]
    omega
  have hall : ∀ x ∈ (l.drop 1).take k, decide (x ≤ t) = true := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    simp only [List.length_take, List.length_drop] at hj
    simp only [List.getElem_take, List.getElem_drop, decide_eq_true_eq]
    refine le_trans ?_ ht
    rcases Nat.lt_or_ge (1 + j) k with h | h
    · exact le_of_lt (List.pairwise_iff_getElem.1 hs (1 + j) k (by omega) (by omega) h)
    · have he : 1 + j = k := by omega
      simp only [he, le_refl]
  have hfil : ((l.drop 1).take k).filter (fun b => decide (b ≤ t)) = (l.drop 1).take k :=
    List.filter_eq_self.2 hall
  have hle := (hsub.filter (fun b => decide (b ≤ t))).length_le
  rw [hfil] at hle
  have hlen : ((l.drop 1).take k).length = k := by
    simp only [List.length_take, List.length_drop]
    omega
  omega

private theorem evalHalf_eq_zero_of_break {S : Spline} (hm : IsFullMesh S.mesh) {tb : ℝ} (htb : tb < 1)
    (hv : S.VanishesFrom tb) {b : ℝ} (hb : b ∈ S.mesh.tBreaks) (hbt : tb ≤ b) (hb1 : b < 1) {t : ℝ}
    (ht : b ≤ t) (x : ℝ) : S.evalHalf t x = 0 := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hb
  have hk1 : k + 1 < S.mesh.tBreaks.length := by
    by_contra hcon
    have he : S.mesh.tBreaks.length - 1 = k := by omega
    have hl := hm.t_last
    rw [List.getLast?_eq_getElem?, he, List.getElem?_eq_getElem hk] at hl
    have h1 : S.mesh.tBreaks[k] = 1 := Option.some.inj hl
    linarith
  unfold CellCert.GivenFields.Spline.evalHalf
  rw [hv _ _ (le_getD_of_le_getElem hm.t_sorted hk (le_cellIndex_of_le hm.t_sorted hk1 ht) hbt htb.le)]
  simp

private theorem exists_vanish_level {S : Spline} (hm : IsFullMesh S.mesh) {tb : ℝ} (htb : tb < 1)
    (hv : S.VanishesFrom tb) (he : ∃ b ∈ S.mesh.tBreaks, tb ≤ b ∧ b < 1) :
    ∃ c < 1, ∀ t, c ≤ t → ∀ x, S.evalHalf t x = 0 := by
  obtain ⟨b, hb, hbt, hb1⟩ := he
  exact ⟨b, hb1, fun t ht x => evalHalf_eq_zero_of_break hm htb hv hb hbt hb1 ht x⟩

private theorem keyVector_vanish_far (P : ShapeParams) (hP : IsShapeParams P) (D : TimeFieldData) (tb : ℝ)
    (hD : IsCompactTimeFieldData tb D) (κ : FieldKey) (hκ : κ ∈ D.keys) :
    ∃ R : ℝ, ∀ σ y, R < ‖y‖ → keyVector P κ (D.amp κ) σ y = 0 := by
  obtain ⟨c, hc1, hc⟩ : ∃ c < 1, ∀ t, c < t → ∀ x, reducedComps P κ (D.amp κ) t x = 0 := by
    by_cases h : κ.label.1 = 0
    · obtain ⟨c1, h1, hs⟩ := exists_vanish_level (hD.field.stream_class κ hκ h).mesh hD.tb_lt
        (hD.typeTwo_vanish κ hκ h).1 (hD.typeTwo_edge κ hκ h).1
      obtain ⟨c2, h2, hw⟩ := exists_vanish_level (hD.field.swirl_class κ hκ h).mesh hD.tb_lt
        (hD.typeTwo_vanish κ hκ h).2 (hD.typeTwo_edge κ hκ h).2
      exact ⟨max c1 c2, max_lt h1 h2, fun t ht x => reducedComps_typeTwo_zero P κ _ h (hD.axisCoef_zero κ hκ h)
        (fun t' h' => hs t' ((le_max_left _ _).trans h')) (fun t' h' => hw t' ((le_max_right _ _).trans h'))
        ht x⟩
    · obtain ⟨c1, h1, hr⟩ := exists_vanish_level (hD.field.radial_class κ hκ h).mesh hD.tb_lt
        (hD.typeOne_vanish κ hκ h).1 (hD.typeOne_edge κ hκ h).1
      obtain ⟨c2, h2, hp⟩ := exists_vanish_level (hD.field.polar_class κ hκ h).mesh hD.tb_lt
        (hD.typeOne_vanish κ hκ h).2 (hD.typeOne_edge κ hκ h).2
      exact ⟨max c1 c2, max_lt h1 h2, fun t ht x => reducedComps_typeOne_zero P κ _ h
        (fun t' h' => hr t' ((le_max_left _ _).trans h')) (fun t' h' => hp t' ((le_max_right _ _).trans h'))
        ht x⟩
  refine ⟨P.chartLength * c / (1 - c), fun σ y hy => ?_⟩
  have hz := hc _ (edge_lt_chartCoord P hP.chartLength_pos hc1 hy) (heightRatio y)
  funext i
  simp only [keyVector, hz, Pi.zero_apply, zero_mul, add_zero, mul_zero]

end Internal

/-- The proposition `CompactFieldSupport`. For valid shape parameters `P` and data `D` with
`IsCompactTimeFieldData tb D` there is `R` with `shapeInfoField P D σ y = 0` for all `σ` and all `y`
with `|y| > R`. -/
theorem compactFieldSupport_holds : CompactFieldSupport := by
  intro P D tb hP hD
  choose! Rf hRf using fun κ (hκ : κ ∈ D.keys) => Internal.keyVector_vanish_far P hP D tb hD κ hκ
  refine ⟨∑ κ ∈ D.keys, |Rf κ|, fun σ y hy => ?_⟩
  have hk : ∀ κ ∈ D.keys, keyVector P κ (D.amp κ) σ y = 0 := fun κ hκ =>
    hRf κ hκ σ y (lt_of_le_of_lt ((le_abs_self _).trans
      (Finset.single_le_sum (fun κ _ => abs_nonneg (Rf κ)) hκ)) hy)
  have hc : complexField P D σ y = 0 := Finset.sum_eq_zero hk
  simp only [shapeInfoField, hc, map_zero]

end GivenShape

end CertCell

end Breakdown
