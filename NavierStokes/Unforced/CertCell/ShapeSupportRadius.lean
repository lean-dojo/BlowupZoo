/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.CertCell.ShapeSupport
public import NavierStokes.Unforced.CertCell.StatementDefsLemmas.GivenShape
public import PDE.Analysis.Scalar.Discrete

/-!
# A field whose amplitudes vanish from a chart time on vanishes outside a ball

A field of shape data whose amplitude splines vanish for chart times `t ≥ tb` vanishes outside the
ball of radius `L tb / (1 - tb)`. `Breakdown.CertCell.GivenShape.compactFieldSupportRadius_holds`
proves it for valid shape parameters `P`: if `IsCompactTimeFieldData tb D` and `HasEdgeBreak tb D`,
then `shapeInfoField P D σ y = 0` whenever `P.chartLength * tb / (1 - tb) < ‖y‖`. The proof shows
that the three reduced components of every key vanish for `t > tb`.
`NavierStokes.Unforced.CertCell.CellLayerPartProofs` and
`NavierStokes.Unforced.CellReduction.PotentialPartsClosed` use the theorem.

## Motivation

The actuators of a certificate must have compact support, with a radius that the cell layer
can compare with its mesh. For a field given by shape data whose amplitude splines vanish for
chart times `t ≥ tb`, this module proves that the field vanishes outside the ball of radius
`L tb / (1 - tb)`. It serves the shape step of the cell layer (question `unforced`).

## The idea

A point with `‖y‖ > L tb / (1 - tb)` has the chart time `t = ‖y‖ / (‖y‖ + L) > tb`. The
pieces of an amplitude spline on the cells that start at a break `≥ tb` are zero
(`Spline.VanishesFrom`), and `tb` itself is a break, so the spline takes the value zero at
every `(t, x)` with `t ≥ tb`. The reduced components of a key are made of these values, of
their derivatives in `t` and `x`, and, for a key with angular wavenumber zero, of the axis
coefficient, which is zero for compact data. A function that vanishes on `(tb, ∞)` has zero
derivative there. So all three components vanish for `t > tb`, each key field vanishes at
`y`, and so does the real part of their sum.

## Main results

* **all** `Breakdown.CertCell.GivenShape.compactFieldSupportRadius_holds`: the proposition
  `CompactFieldSupportRadius`. For valid shape parameters `P` and field data `D` with
  `IsCompactTimeFieldData tb D` and `HasEdgeBreak tb D`: `shapeInfoField P D σ y = 0` for all
  `σ` and all `y` with `P.chartLength * tb / (1 - tb) < ‖y‖`.

The 10 private lemmas give the cell index beyond a break, the vanishing of the spline values
for `t ≥ tb`, the vanishing of the reduced components for `t > tb` for both types of keys,
and the inequality `tb < chartCoord P y`.

## Relations

`Breakdown.CertCell.GivenShape.CompactFieldSupportRadius` is defined in
`NavierStokes.Unforced.CertCell.ShapeSupport`. The theorem is used by
`NavierStokes.Unforced.CertCell.CellLayerPartProofs`,
`NavierStokes.Unforced.CertCell.CellLayerConclusion` and
`NavierStokes.Unforced.CellReduction.PotentialPartsClosed`.

## What stays open

Nothing: the statement is proved for all compact field data. That `tb` is a break of every
amplitude mesh (`HasEdgeBreak`) is a hypothesis on the data.
-/

open PDE.Analysis

@[expose] public section

noncomputable section

namespace Breakdown

namespace CertCell

namespace GivenShape

open CellCert.GivenFields (Spline cellIndex weightPoly radialScale heightDeriv heightRatio)

namespace Internal

private theorem index_le_cellIndex {l : List ℝ} (hs : l.Pairwise (· < ·)) {k : ℕ} (hk : k + 1 < l.length)
    {t : ℝ} (ht : l[k] ≤ t) : k ≤ cellIndex l t := by
  have hall : ∀ b ∈ (l.drop 1).take k, decide (b ≤ t) = true := by
    intro b hb
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
    simp only [List.length_take, List.length_drop] at hj
    simp only [List.getElem_take, List.getElem_drop, decide_eq_true_eq]
    rcases Nat.lt_or_ge (1 + j) k with h | h
    · exact (List.pairwise_iff_getElem.1 hs (1 + j) k (by omega) (by omega) h).le.trans ht
    · have he : 1 + j = k := by omega
      simpa only [he] using ht
  have hsub := (take_drop_one_sublist_dropLast l hk).filter (fun b => decide (b ≤ t))
  rw [List.filter_eq_self.2 hall] at hsub
  have hlen : ((l.drop 1).take k).length = k := by
    simp only [List.length_take, List.length_drop]
    omega
  have h := hsub.length_le
  rw [hlen] at h
  exact h

private theorem evalHalf_zero_beyond {S : Spline} (hm : IsFullMesh S.mesh) {tb : ℝ} (htb : tb < 1)
    (hv : S.VanishesFrom tb) (hb : tb ∈ S.mesh.tBreaks) {t : ℝ} (ht : tb ≤ t) (x : ℝ) :
    S.evalHalf t x = 0 := by
  obtain ⟨k, hk, hkt⟩ := List.getElem_of_mem hb
  have hk1 : k + 1 < S.mesh.tBreaks.length := by
    by_contra hcon
    have he : S.mesh.tBreaks.length - 1 = k := by omega
    have hl := hm.t_last
    rw [List.getLast?_eq_getElem?, he, List.getElem?_eq_getElem hk, hkt] at hl
    have h1 : tb = 1 := Option.some.inj hl
    linarith
  have hi := index_le_cellIndex hm.t_sorted hk1 (hkt ▸ ht)
  have hle := getElem_le_getD_of_le hm.t_sorted hk hi (hkt ▸ htb.le)
  rw [hkt] at hle
  unfold CellCert.GivenFields.Spline.evalHalf
  rw [hv _ _ hle]
  simp

private theorem reducedComps_zero_past_edge (P : ShapeParams) (D : TimeFieldData) {tb : ℝ}
    (hD : IsCompactTimeFieldData tb D) (he : HasEdgeBreak tb D) (κ : FieldKey) (hκ : κ ∈ D.keys)
    {t : ℝ} (ht : tb < t) (x : ℝ) : reducedComps P κ (D.amp κ) t x = 0 := by
  by_cases h : κ.label.1 = 0
  · exact reducedComps_typeTwo_zero P κ _ h (hD.axisCoef_zero κ hκ h)
      (fun t' h' => evalHalf_zero_beyond (hD.field.stream_class κ hκ h).mesh hD.tb_lt
        (hD.typeTwo_vanish κ hκ h).1 ((he κ hκ).2 h).1 h')
      (fun t' h' => evalHalf_zero_beyond (hD.field.swirl_class κ hκ h).mesh hD.tb_lt
        (hD.typeTwo_vanish κ hκ h).2 ((he κ hκ).2 h).2 h') ht x
  · exact reducedComps_typeOne_zero P κ _ h
      (fun t' h' => evalHalf_zero_beyond (hD.field.radial_class κ hκ h).mesh hD.tb_lt
        (hD.typeOne_vanish κ hκ h).1 ((he κ hκ).1 h).1 h')
      (fun t' h' => evalHalf_zero_beyond (hD.field.polar_class κ hκ h).mesh hD.tb_lt
        (hD.typeOne_vanish κ hκ h).2 ((he κ hκ).1 h).2 h') ht x

end Internal

/-- The proposition `CompactFieldSupportRadius`. For valid shape parameters `P` and field data `D`
with `IsCompactTimeFieldData tb D` and `HasEdgeBreak tb D`: `shapeInfoField P D σ y = 0` for all `σ`
and all `y` with `P.chartLength * tb / (1 - tb) < ‖y‖`. -/
theorem compactFieldSupportRadius_holds : CompactFieldSupportRadius := by
  intro P D tb hP hD he σ y hy
  have ht := edge_lt_chartCoord P hP.chartLength_pos hD.tb_lt hy
  have hk : ∀ κ ∈ D.keys, keyVector P κ (D.amp κ) σ y = 0 := by
    intro κ hκ
    have hz := Internal.reducedComps_zero_past_edge P D hD he κ hκ ht (heightRatio y)
    funext i
    simp only [keyVector, hz, Pi.zero_apply, zero_mul, add_zero, mul_zero]
  have hc : complexField P D σ y = 0 := Finset.sum_eq_zero hk
  simp only [shapeInfoField, hc, map_zero]

end GivenShape

end CertCell

end Breakdown
