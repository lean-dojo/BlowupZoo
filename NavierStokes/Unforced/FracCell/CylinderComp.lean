/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.FracCell.MeshFarRegular
public import NavierStokes.Unforced.FracCell.LowEntry
public import PDE.Analysis.MeasureTheory.AlmostEverywhere
public import PDE.Analysis.MeasureTheory.Product

/-!
# A measurable field stays measurable in cylinder coordinates

The preimage of a null set of `ℝ³` under `((r, z), θ) ↦ (r cos θ, r sin θ, z)` is a null set, with
no restriction on `r` or `θ`. `Breakdown.CellCert.CellAnalysis.cylinderComp` deduces
`CylinderCompStatement`: if a field `f` of linear maps on `ℝ³` is strongly measurable up to a null
set, so is `((r, z), θ) ↦ f(cylPoint r θ z)`. The first fact is
`Breakdown.CellCert.CellAnalysis.CylinderCompInternal.qmp_full`, which
`NavierStokes.Unforced.CertCell.PatchModeWeak` and two other modules use.
`NavierStokes.Unforced.FracCell.CellAnalysisAssembly`, `NavierStokes.Unforced.FracCell.FinalChain`
and `NavierStokes.Unforced.FracCell.GivenModelCover` use the theorem.

## Motivation

The modes of a field are integrals of `(r, z, θ) ↦ f(r cos θ, r sin θ, z)`. If `f` is only
measurable up to a null set, is this function of three real variables measurable up to a null
set? This module proves it for all `(r, z, θ)`, also for `r ≤ 0` and for all angles. It serves
the analogue with fractional dissipation, in the bound of one cell; the cell layer of the
unforced equations also reaches it (question `unforced`).

## The idea

The claim holds if the map `(r, z, θ) ↦ (r cos θ, r sin θ, z)` sends no set of positive
measure to a null set of `ℝ³`. On the region `r > 0`, `-π < θ < π` this is known from the
change of variables. The rest of the parameter space is covered by two null sets, the plane
`r = 0` and the planes `θ = kπ`, and by countably many copies of that region: the shifts
`θ ↦ θ - 2πn` and the flips `(r, θ) ↦ (-r, θ - π - 2πn)`. Shifts and flips preserve the
measure and give the same point of `ℝ³`.

## Main results

* **general lemma** `Breakdown.CellCert.CellAnalysis.cylinderComp`: the proposition
  `CylinderCompStatement`: if a field of linear maps `f` on `ℝ³` is strongly measurable up to
  a null set, then so is `((r, z), θ) ↦ f(cylPoint r θ z)` on `(ℝ × ℝ) × ℝ`.
* **general lemma** `Breakdown.CellCert.CellAnalysis.CylinderCompInternal.qmp_full`: the map
  `((r, z), θ) ↦ cylPoint r θ z` on all of `(ℝ × ℝ) × ℝ` is quasi measure preserving: the
  preimage of a null set is a null set.

The module has 4 further lemmas: shifts and flips preserve the measure, and the sets `r = 0`
and `θ ∈ πℤ` are null.

## Relations

The proposition `Breakdown.CellCert.CellAnalysis.CylinderCompStatement` is defined in
`NavierStokes.Unforced.FracCell.MeshFarRegular`. The statement on the region `r > 0`,
`-π < θ < π` comes from `NavierStokes.Unforced.FracCell.LowEntry`. The result is used by
`NavierStokes.Unforced.FracCell.CellAnalysisAssembly`, `NavierStokes.Unforced.FracCell.FinalChain`
and `NavierStokes.Unforced.FracCell.GivenModelCover`; the second lemma is used by
`NavierStokes.Unforced.CertCell.PatchModeWeak`, `NavierStokes.Unforced.CertCell.PinHalfPlane`
and `NavierStokes.Unforced.CertCell.TailFlipDecay`.

## What stays open

Nothing: the lemmas are proved in full generality as stated.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set Real

noncomputable section

namespace Breakdown.CellCert.CellAnalysis.CylinderCompInternal

open LowEntry.Internal

/-- The map `((r, z), θ) ↦ cylPoint r θ z` on all of `(ℝ × ℝ) × ℝ` is quasi measure preserving: the
preimage of a null set is a null set. -/
theorem qmp_full : QuasiMeasurePreserving cylArg (volume : Measure ((ℝ × ℝ) × ℝ)) volume := by
  refine ⟨cylArg_meas.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_⟩
  rw [Measure.map_apply cylArg_meas hs]
  set U : Set ((ℝ × ℝ) × ℝ) := (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) ×ˢ Ioo (-π) π with hU
  have hA : volume (cylArg ⁻¹' s ∩ U) = 0 := by
    have h1 := qmp.preimage_null h0
    rw [muU_eq, Measure.restrict_apply (cylArg_meas hs)] at h1
    exact h1
  have hAm : MeasurableSet (cylArg ⁻¹' s ∩ U) :=
    (cylArg_meas hs).inter ((measurableSet_Ioi.prod MeasurableSet.univ).prod measurableSet_Ioo)
  have hsub : cylArg ⁻¹' s ⊆ ({q | q.1.1 = 0} ∪ {q | ∃ k : ℤ, q.2 = k * π}) ∪
      ((⋃ n : ℤ, Prod.map (id : ℝ × ℝ → ℝ × ℝ) (fun t : ℝ => t - n * (2 * π)) ⁻¹' (cylArg ⁻¹' s ∩ U)) ∪
       (⋃ n : ℤ, Prod.map (Prod.map (fun r : ℝ => -r) (id : ℝ → ℝ)) (fun t : ℝ => t - (π + n * (2 * π))) ⁻¹'
          (cylArg ⁻¹' s ∩ U))) := by
    intro q hq
    obtain ⟨⟨r, z⟩, θ⟩ := q
    by_cases hr : r = 0
    · exact Or.inl (Or.inl hr)
    by_cases hk : ∃ k : ℤ, θ = k * π
    · exact Or.inl (Or.inr hk)
    push Not at hk
    refine Or.inr ?_
    rcases lt_or_gt_of_ne hr with hneg | hpos
    · refine Or.inr (mem_iUnion.2 ⟨toIocDiv two_pi_pos (-π) (θ - π), ?_⟩)
      set n := toIocDiv two_pi_pos (-π) (θ - π)
      have hm := toIocMod_mem_Ioc two_pi_pos (-π) (θ - π)
      have he := self_sub_toIocDiv_zsmul two_pi_pos (-π) (θ - π)
      rw [zsmul_eq_mul] at he
      have hlt : θ - π - n * (2 * π) < π := by
        rw [he]
        refine lt_of_le_of_ne (by linarith [hm.2]) ?_
        intro h
        apply hk (2 * n + 2)
        rw [← he] at h
        push_cast
        linarith
      refine ⟨?_, ⟨⟨?_, trivial⟩, ?_, ?_⟩⟩
      · show cylPoint (-r) (θ - (π + n * (2 * π))) z ∈ s
        have e : cylPoint (-r) (θ - (π + n * (2 * π))) z = cylPoint r θ z := by
          have e1 : θ - (π + n * (2 * π)) = (θ - n * (2 * π)) - π := by ring
          unfold cylPoint
          rw [e1, Real.cos_sub_pi, Real.sin_sub_pi, Real.cos_sub_int_mul_two_pi,
            Real.sin_sub_int_mul_two_pi, neg_mul_neg, neg_mul_neg]
        rw [e]; exact hq
      · show 0 < -r
        linarith
      · show -π < θ - (π + n * (2 * π))
        have := hm.1
        rw [← he] at this
        linarith
      · show θ - (π + n * (2 * π)) < π
        linarith
    · refine Or.inl (mem_iUnion.2 ⟨toIocDiv two_pi_pos (-π) θ, ?_⟩)
      set n := toIocDiv two_pi_pos (-π) θ
      have hm := toIocMod_mem_Ioc two_pi_pos (-π) θ
      have he := self_sub_toIocDiv_zsmul two_pi_pos (-π) θ
      rw [zsmul_eq_mul] at he
      have hlt : θ - n * (2 * π) < π := by
        rw [he]
        refine lt_of_le_of_ne (by linarith [hm.2]) ?_
        intro h
        apply hk (2 * n + 1)
        rw [← he] at h
        push_cast
        linarith
      refine ⟨?_, ⟨⟨?_, trivial⟩, ?_, hlt⟩⟩
      · show cylPoint r (θ - n * (2 * π)) z ∈ s
        have e : cylPoint r (θ - n * (2 * π)) z = cylPoint r θ z := by
          unfold cylPoint
          rw [Real.cos_sub_int_mul_two_pi, Real.sin_sub_int_mul_two_pi]
        rw [e]; exact hq
      · exact hpos
      · show -π < θ - n * (2 * π)
        have := hm.1
        rw [← he] at this
        linarith
  refine measure_mono_null hsub (measure_union_null (measure_union_null volume_setOf_fst_fst_eq_zero volume_setOf_snd_eq_int_mul_pi)
    (measure_union_null (measure_iUnion_null fun n => ?_) (measure_iUnion_null fun n => ?_)))
  · rw [(measurePreserving_prodMap_id_sub_right _).measure_preimage hAm.nullMeasurableSet]; exact hA
  · rw [(measurePreserving_prodMap_neg_id_sub_right _).measure_preimage hAm.nullMeasurableSet]; exact hA

end Breakdown.CellCert.CellAnalysis.CylinderCompInternal

namespace Breakdown.CellCert.CellAnalysis

theorem cylinderComp : CylinderCompStatement := by
  intro f hf
  exact hf.comp_quasiMeasurePreserving CylinderCompInternal.qmp_full
