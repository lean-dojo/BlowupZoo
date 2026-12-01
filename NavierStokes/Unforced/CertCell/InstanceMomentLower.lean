/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.InstanceGeneratorForm
public import NavierStokes.Unforced.CertCell.InstanceMomentUpper
import PDE.Analysis.MeasureTheory.AlmostEverywhere

/-!
# The pairing of a field with the lower half of a generator is the lower moment

A generator field lives in the solid of a cell and in its mirror image below the plane `y₃ = 0`. The
main result is `Breakdown.CertCell.Instance.generator_lower_pairing`: for row values with
`IsRowValues` and a measurable, periodic `F` that is square integrable over a period, the pairing of
`F` with the generator of the row `a` cut to `y₃ < 0` equals `R.lowerMoment M.box m a F`. This
number is an integral over the rectangle of the cell, with the mode of `F` read at `(r, -z)`.
`Breakdown.CertCell.generatorPairingMoments_holds` uses it.

## Motivation

A generator field lives in the solid of a cell and in its mirror image below the plane
`y₃ = 0`. The pairing of a right side `F` with the generator is the sum of the pairings with
the two halves. This module computes the pairing with the lower half as an integral over
the rectangle of the cell, the number `lowerMoment`. It serves the moment formula
`GeneratorPairingMoments` of the instance part of the cell layer (question `unforced`).

## The idea

Below the plane the generator has the phase of the flipped label and the amplitude
`frameSign c · rowPartFactor · φ_c(r, -z)`. Its support in the half plane `(r, z)` is the
mirror image `lowerSet K` of the rectangle of the cell. The general formula for the pairing
with a field of this form (from the module for the upper half) gives `2π` times the integral
over `lowerSet K` of `r` times the real part of the conjugate mode of `F` against the
amplitude. The reflection `(r, z) ↦ (r, -z)` preserves the area and maps the rectangle onto
the lower set up to the line `z = 0`, which has measure zero. The change of variables gives
the integral over the rectangle with the mode of `F` read at `(r, -z)`.

## Main results

* **all** `Breakdown.CertCell.Instance.generator_lower_pairing`: for row values with
  `IsRowValues` and a measurable, periodic `F` that is square integrable over a period, the
  pairing `periodPairing` of `F` with the generator field of the row `a` cut to `y₃ < 0`
  equals `R.lowerMoment M.box m a F`.
* **all** `Breakdown.CertCell.Instance.Internal.MomentLower.lower_pairing`: the same identity
  for a valid mesh, without the other conditions on the row values.
* **all** `Breakdown.CertCell.Instance.Internal.MomentLower.lower_indicator_eq`: the generator
  cut to `y₃ < 0` is a field of the form used by the pairing formula, with the label
  `labelFlip ι`, the set `lowerSet` and the amplitude `lowerCoef`.
* **definition** `Breakdown.CertCell.Instance.Internal.MomentLower.lowerSet`,
  `Breakdown.CertCell.Instance.Internal.MomentLower.lowerCoef`: the set of `(r, z)` with
  `z < 0` and `(r, -z)` in the rectangle, and the amplitude of the lower half.
* **definition** `Breakdown.CertCell.Instance.Internal.MomentLower.heightFlip`: the
  reflection `(r, z) ↦ (r, -z)` as a measurable equivalence.
* **general lemma** `Breakdown.CertCell.Instance.Internal.MomentLower.preimage_ae_rect`: the
  preimage of `lowerSet K` under the reflection equals the rectangle of `K` up to a null set.

There are 7 further lemmas, on the reflection, on the lower set and on the continuity of the
amplitude.

## Relations

The module uses `Breakdown.CertCell.Instance.pairing_planeSet_moment` of
`NavierStokes.Unforced.CertCell.InstanceMomentUpper` and
`Breakdown.CertCell.Instance.generatorField_eq` of
`NavierStokes.Unforced.CertCell.InstanceGeneratorForm`. `generator_lower_pairing` is used in
`NavierStokes.Unforced.CertCell.CellLayerConclusion`, in
`Breakdown.CertCell.generatorPairingMoments_holds`.

## What stays open

Nothing: the identity is proved for every measurable field that is square integrable over a
period.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory

noncomputable section

namespace Breakdown.CertCell.Instance

open Breakdown Breakdown.CertCell
open Breakdown.CellCert.CellAnalysis (CellBox IsCellBox cylRadius cylHeight)

namespace Internal.MomentLower

def lowerSet (K : CellBox) : Set (ℝ × ℝ) := {p | p.2 < 0 ∧ (p.1, -p.2) ∈ K.rect}

def lowerCoef {count rowCount : ℕ} (R : RowValues count rowCount) (box : Fin count → CellBox) (a : Fin rowCount)
    (p : ℝ × ℝ) (c : Fin 3) : ℂ :=
  (frameSign c : ℂ) * rowPartFactor (R.realPart a) * R.testValue box a c (p.1, -p.2)

/-- Below the plane `y 2 = 0`, the generator field of the row `a` has the phase of the label
`labelFlip (R.labelOf a)` and the amplitude `lowerCoef R M.box a`. Precisely, the indicator of
`{y | y 2 < 0}` of `R.generatorField M.box m a σ` equals the indicator of
`{y | pointPlane y ∈ lowerSet (M.box (R.cellOf a))}` of the sum over `c : Fin 3` of `(labelPhase m
(labelFlip (R.labelOf a)) σ (pointAngle y) * lowerCoef R M.box a (pointPlane y) c).re • frameUnit
(pointAngle y) c`. -/
theorem lower_indicator_eq {rowCount : ℕ} (M : CellMesh) (R : RowValues M.count rowCount) (m : ℕ)
    (a : Fin rowCount) (σ : ℝ) (y : Space) :
    Set.indicator {y : Space | y 2 < 0} (R.generatorField M.box m a σ) y =
      Set.indicator {y | pointPlane y ∈ lowerSet (M.box (R.cellOf a))} (fun y => ∑ c : Fin 3,
        (labelPhase m (labelFlip (R.labelOf a)) σ (pointAngle y) *
          lowerCoef R M.box a (pointPlane y) c).re • frameUnit (pointAngle y) c) y := by
  by_cases hy : y 2 < 0
  · have hz : ¬ 0 ≤ y 2 := not_le.2 hy
    rw [Set.indicator_of_mem (show y ∈ {y : Space | y 2 < 0} from hy), generatorField_eq]
    have hmem : y ∈ (M.box (R.cellOf a)).solid ↔ pointPlane y ∈ lowerSet (M.box (R.cellOf a)) := by
      simp only [CellBox.solid, lowerSet, CellBox.rect, pointPlane, cylHeight, Set.mem_ofPred_eq,
        Set.mem_prod, Set.mem_Icc, abs_of_neg hy]
      tauto
    by_cases hs : y ∈ (M.box (R.cellOf a)).solid
    · rw [Set.indicator_of_mem hs, Set.indicator_of_mem (show y ∈ {y | pointPlane y ∈ lowerSet _} from hmem.1 hs)]
      refine Finset.sum_congr rfl fun c _ => ?_
      simp only [ite_eq_right hz, lowerCoef]
    · rw [Set.indicator_of_notMem hs,
        Set.indicator_of_notMem (show y ∉ {y | pointPlane y ∈ lowerSet _} from fun h => hs (hmem.2 h))]
  · rw [Set.indicator_of_notMem (show y ∉ {y : Space | y 2 < 0} from hy),
      Set.indicator_of_notMem (show y ∉ {y | pointPlane y ∈ lowerSet (M.box (R.cellOf a))} from
        fun h => hy h.1)]

theorem continuous_lowerCoef {count rowCount : ℕ} (R : RowValues count rowCount) (box : Fin count → CellBox)
    (a : Fin rowCount) (c : Fin 3) : Continuous fun p => lowerCoef R box a p c := by
  unfold lowerCoef RowValues.testValue CellPoly.eval CellBox.refR CellBox.refZ
  fun_prop

/-- The reflection `(r, z) ↦ (r, -z)` as a measurable equivalence. -/
def heightFlip : ℝ × ℝ ≃ᵐ ℝ × ℝ := MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) (MeasurableEquiv.neg ℝ)

theorem heightFlip_apply (q : ℝ × ℝ) : heightFlip q = (q.1, -q.2) := rfl

theorem heightFlip_mp : MeasurePreserving heightFlip volume volume := by
  have h := (MeasurePreserving.id (volume : Measure ℝ)).prod (Measure.measurePreserving_neg (volume : Measure ℝ))
  rw [← Measure.volume_eq_prod] at h
  exact h

theorem lowerSet_sub_image (K : CellBox) : lowerSet K ⊆ heightFlip '' K.rect := by
  intro p hp
  exact ⟨(p.1, -p.2), hp.2, by simp [heightFlip_apply]⟩

theorem isCompact_image (K : CellBox) : IsCompact (heightFlip '' K.rect) :=
  (isCompact_Icc.prod isCompact_Icc).image (by
    show Continuous fun q : ℝ × ℝ => heightFlip q
    simp only [heightFlip_apply]
    fun_prop)

theorem measurableSet_lowerSet (K : CellBox) : MeasurableSet (lowerSet K) := by
  have h1 : MeasurableSet {p : ℝ × ℝ | p.2 < 0} := measurableSet_lt measurable_snd measurable_const
  have h2 : MeasurableSet {p : ℝ × ℝ | (p.1, -p.2) ∈ K.rect} :=
    (measurableSet_Icc.prod measurableSet_Icc).preimage (by fun_prop)
  exact h1.inter h2

/-- For a cell box `K` with `IsCellBox K`, the preimage of `lowerSet K` under the reflection
`heightFlip` equals the rectangle `K.rect` up to a null set. Here `lowerSet K` is the set of `p`
with `p.2 < 0` and `(p.1, -p.2)` in `K.rect`. -/
theorem preimage_ae_rect (K : CellBox) (hK : IsCellBox K) :
    (heightFlip ⁻¹' lowerSet K : Set (ℝ × ℝ)) =ᵐ[volume] K.rect := by
  refine (ae_eq_set).2 ⟨?_, ?_⟩
  · refine measure_mono_null (fun q hq => ?_) measure_empty
    obtain ⟨⟨_, h2⟩, h3⟩ := hq
    simp only [heightFlip_apply, neg_neg] at h2
    exact absurd h2 h3
  · refine measure_mono_null (fun q hq => ?_) volume_setOf_snd_eq_zero
    obtain ⟨h1, h2⟩ := hq
    have hz : 0 ≤ q.2 := le_trans hK.z_order.1 (Set.mem_prod.1 h1).2.1
    have hn : ¬ (0 < q.2) := fun h => h2 ⟨by simp [heightFlip_apply]; exact h, by simp [heightFlip_apply]; exact h1⟩
    show q.2 = 0
    linarith [not_lt.1 hn]

/-- The pairing of `F` with the lower half of a generator field is the lower moment of its row. For
a valid mesh and a measurable `F` that is square integrable over a period, `periodPairing` of `F`
with the generator field of the row `a` cut to `y₃ < 0` equals `R.lowerMoment M.box m a F`. The
proof writes the cut generator as a field with the label `labelFlip`, the set `lowerSet` and the
amplitude `lowerCoef` (`lower_indicator_eq`), applies `pairing_planeSet_moment`, and changes
variables by the reflection `heightFlip`, which maps the rectangle onto `lowerSet` up to a null set
(`preimage_ae_rect`). -/
theorem lower_pairing {rowCount : ℕ} (M : CellMesh) (R : RowValues M.count rowCount) (m : ℕ)
    (hM : IsCellMesh M) (F : ℝ → Space → Space)
    (hFm : AEStronglyMeasurable (fun z : ℝ × Space => F z.1 z.2) volume)
    (hF2 : periodLIntegral (fun σ y => ‖F σ y‖ ^ 2) < ⊤) (a : Fin rowCount) :
    periodPairing F (fun σ y => Set.indicator {y : Space | y 2 < 0} (R.generatorField M.box m a σ) y) =
      R.lowerMoment M.box m a F := by
  set K := M.box (R.cellOf a) with hKdef
  have hK : IsCellBox K := hM.box_valid _
  have hfun : (fun σ y => Set.indicator {y : Space | y 2 < 0} (R.generatorField M.box m a σ) y) =
      fun σ y => Set.indicator {y | pointPlane y ∈ lowerSet K} (fun y => ∑ c : Fin 3,
        (labelPhase m (labelFlip (R.labelOf a)) σ (pointAngle y) *
          lowerCoef R M.box a (pointPlane y) c).re • frameUnit (pointAngle y) c) y := by
    funext σ y
    exact lower_indicator_eq M R m a σ y
  obtain ⟨C, hC⟩ := (isCompact_image K).exists_bound_of_continuousOn
    (f := fun p => ∑ c : Fin 3, ‖lowerCoef R M.box a p c‖)
    (continuous_finsetSum _ fun c _ => (continuous_lowerCoef R M.box a c).norm).continuousOn
  have hCb : ∀ p ∈ lowerSet K, ∀ c, ‖lowerCoef R M.box a p c‖ ≤ C := by
    intro p hp c
    have h1 := hC p (lowerSet_sub_image K hp)
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)] at h1
    exact (Finset.single_le_sum (f := fun c => ‖lowerCoef R M.box a p c‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ c)).trans h1
  have hS0 : lowerSet K ⊆ {p | 0 ≤ p.1} := fun p hp =>
    le_trans hK.r_order.1 (Set.mem_prod.1 hp.2).1.1
  rw [hfun, pairing_planeSet_moment F hFm hF2 m (labelFlip (R.labelOf a)) (lowerSet K) (measurableSet_lowerSet K)
    ((isCompact_image K).isBounded.subset (lowerSet_sub_image K)) hS0 (lowerCoef R M.box a)
    (fun c => (continuous_lowerCoef R M.box a c).measurable) C hCb]
  unfold RowValues.lowerMoment
  congr 1
  rw [← heightFlip_mp.setIntegral_preimage_emb heightFlip.measurableEmbedding, setIntegral_congr_set
    (preimage_ae_rect K hK)]
  refine setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) fun q _ => ?_
  simp only [heightFlip_apply, lowerCoef, neg_neg, Prod.mk.eta]
  congr 2
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  ring

end Internal.MomentLower

/-- For row values with `IsRowValues`, the pairing with the lower half of a generator is the lower
moment. Here `F` is measurable, periodic and square integrable over a period, the generator field of
the row `a` is cut to `y₃ < 0`, and the lower moment is `R.lowerMoment M.box m a F`. The proof is
`lower_pairing` applied to the valid mesh of the row values. -/
theorem generator_lower_pairing {rowCount : ℕ} (M : CellMesh) (R : RowValues M.count rowCount) (m : ℕ) (tauMax : ℝ)
    (hR : IsRowValues M R m tauMax) (F : ℝ → Space → Space)
    (hFm : AEStronglyMeasurable (fun z : ℝ × Space => F z.1 z.2) volume)
    (_hFp : IsTimePeriodic F) (hF2 : periodLIntegral (fun σ y => ‖F σ y‖ ^ 2) < ⊤) (a : Fin rowCount) :
    periodPairing F (fun σ y => Set.indicator {y : Space | y 2 < 0} (R.generatorField M.box m a σ) y) =
      R.lowerMoment M.box m a F :=
  Internal.MomentLower.lower_pairing M R m hR.mesh_valid F hFm hF2 a

end Breakdown.CertCell.Instance
