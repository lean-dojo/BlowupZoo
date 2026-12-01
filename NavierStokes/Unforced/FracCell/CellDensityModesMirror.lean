/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.CellDensityModesParts

/-!
# The density of the form is symmetric under the reflection `z ↦ -z`

## Motivation

The solid of a cell consists of a ring above the plane `z = 0` and of its mirror image. To
reduce the integral of the density over the solid to the upper ring, the density must take the
same value at a point and at its mirror image. This module proves it, given that the weak
derivatives of a field of second order transform under the reflection as those of a smooth
symmetric field. It serves the analogue with fractional dissipation (question `unforced`).

## The idea

The reflection is `mirror u = (u_0, u_1, -u_2)`, so `mirror u i = sgn i · u i` with
`sgn = (1, 1, -1)`. A field of second order is in the symmetry class: `v(mirror y) = mirror v(y)`
almost everywhere. Then `G(mirror y) u = mirror (G(y) (mirror u))` and the analogous rule for
`H` hold almost everywhere (`GradientMirrorStatement`). In entries a matrix conjugated by the
reflection has the entries `sgn a · sgn b · M_ab`. The squares `entrySq`, `‖curl‖²`,
`fullSecondSq`, `curlGradSq` and the pairing `entryInner` do not change under this conjugation.
The term `jForm` does not change either, when the strain is conjugated and the gradient of the
curl is conjugated with a minus sign; this is how the model fields transform by
`IsModelMirror`. The weight is invariant too. The plane `z = 0` is a null set, so the equality
holds at almost every point of the solid.

## Main results

* **all** `Breakdown.CellCert.CellAnalysis.densityMirror_of`: `GradientMirrorStatement` implies
  `DensityMirrorStatement`: for form data `c`, a cell box `K` with a mirror symmetric model, and
  an admissible tuple `x`, at almost every `y` of `K.solid` the density `localDensity c α x` and
  the pairings `⟨G, modelPinField_i⟩` take the same value at `mirror y` and at `y`.
* **definition** `Breakdown.CellCert.CellAnalysis.GradientMirrorStatement`: for every field of
  second order, at almost every `y`, `G (mirror y) u = mirror (G y (mirror u))` for all `u`, and
  `H (mirror y) u u' = mirror (H y (mirror u) (mirror u'))` for all `u`, `u'`.
* **definition** `Breakdown.FracInternal.CellDensityModesMirror.sgn`: the signs `(1, 1, -1)`;
  `Breakdown.FracInternal.CellDensityModesMirror.mirror_apply` says `mirror u i = sgn i · u i`.
* **general lemma** `Breakdown.FracInternal.CellDensityModesMirror.entry_conj`,
  `Breakdown.FracInternal.CellDensityModesMirror.second_conj`: the entries of a matrix and of a
  bilinear map conjugated by the reflection.
* **general lemma** `Breakdown.FracInternal.CellDensityModesMirror.entrySq_mirror`,
  `Breakdown.FracInternal.CellDensityModesMirror.curl_mirror`,
  `Breakdown.FracInternal.CellDensityModesMirror.fullSecond_mirror`,
  `Breakdown.FracInternal.CellDensityModesMirror.curlGrad_mirror`,
  `Breakdown.FracInternal.CellDensityModesMirror.entryInner_mirror`: the four squares and the
  pairing are invariant under the conjugation.
* **general lemma** `Breakdown.FracInternal.CellDensityModesMirror.jForm_mirror`: `jForm` is
  invariant when `S` and `G` are conjugated, `Gm` is conjugated with a minus sign, and `v` is
  reflected.
* **general lemma** `Breakdown.FracInternal.CellDensityModesMirror.ae_height_ne`: almost every point
  of `ℝ³` has `cylHeight y ≠ 0`.

The other 11 public declarations are coordinate formulas for vectors, matrices, the inner
product and the curl, and the plane `z = 0` as a subspace.

## Relations

The statement `Breakdown.CellCert.CellAnalysis.DensityMirrorStatement` is in
`NavierStokes.Unforced.FracCell.CellDensityModesParts`. The theorem is used by
`NavierStokes.Unforced.FracCell.CellDensityModes`. The coordinate lemmas are used by
`NavierStokes.Unforced.FracCell.CellDensityModesWeak`,
`NavierStokes.Unforced.FracCell.CellDensityModesBound`,
`NavierStokes.Unforced.FracCell.CellDensityModesCoupling`,
`NavierStokes.Unforced.FracCell.LayoutRowValueVolume` and
`NavierStokes.Unforced.FracCell.RadialAxisCross`.

## What stays open

`GradientMirrorStatement` is a hypothesis here. It is proved in
`NavierStokes.Unforced.FracCell.CellDensityModesWeak`
(`Breakdown.CellCert.CellAnalysis.gradientMirror`).
-/

@[expose] public section

open MeasureTheory Real

noncomputable section

namespace Breakdown.FracInternal.CellDensityModesMirror

open SteadyCert CellCert CellCert.CellAnalysis

def sgn : Fin 3 → ℝ := ![1, 1, -1]

theorem mirror_apply (u : Space) (i : Fin 3) : mirror u i = sgn i * u i := by
  fin_cases i <;> simp [mirror, sgn]

theorem sgn_sq (i : Fin 3) : sgn i * sgn i = 1 := by fin_cases i <;> simp [sgn]

theorem mirror_unit (b : Fin 3) : mirror (unitVector b) = sgn b • unitVector b := by
  ext i; rw [mirror_apply]; fin_cases i <;> fin_cases b <;> simp [sgn, unitVector]

theorem entry_conj {M' M : Space →L[ℝ] Space} (hM : ∀ u, M' u = mirror (M (mirror u))) (a b : Fin 3) :
    entry M' a b = sgn a * sgn b * entry M a b := by
  simp only [entry]
  rw [hM, mirror_apply, mirror_unit, map_smul, PiLp.smul_apply, smul_eq_mul]
  ring

theorem entry_conj_neg {M' M : Space →L[ℝ] Space} (hM : ∀ u, M' u = -mirror (M (mirror u))) (a b : Fin 3) :
    entry M' a b = -(sgn a * sgn b * entry M a b) := by
  simp only [entry]
  rw [hM, PiLp.neg_apply, mirror_apply, mirror_unit, map_smul, PiLp.smul_apply, smul_eq_mul]
  ring


theorem second_conj {H' H : Space →L[ℝ] Space →L[ℝ] Space}
    (hH : ∀ u u', H' u u' = mirror (H (mirror u) (mirror u'))) (a b l : Fin 3) :
    H' (unitVector a) (unitVector b) l = sgn a * sgn b * sgn l * H (unitVector a) (unitVector b) l := by
  rw [hH, mirror_apply, mirror_unit, mirror_unit, map_smul, map_smul]
  simp only [FunLike.coe_smul, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul]
  ring

theorem entrySq_mirror {G' G : Space →L[ℝ] Space} (hG : ∀ u, G' u = mirror (G (mirror u))) :
    entrySq G' = entrySq G := by
  simp only [CellCert.entrySq_eq, entry_conj hG, Fin.sum_univ_three, sgn]
  simp

theorem curl_mirror {G' G : Space →L[ℝ] Space} (hG : ∀ u, G' u = mirror (G (mirror u))) :
    ‖curlOf G'‖ ^ 2 = ‖curlOf G‖ ^ 2 := by
  simp only [EuclideanSpace.real_norm_sq_eq, CellCert.curl_apply, entry_conj hG, Fin.sum_univ_three, sgn, permSign]
  simp
  ring

theorem fullSecond_mirror {H' H : Space →L[ℝ] Space →L[ℝ] Space}
    (hH : ∀ u u', H' u u' = mirror (H (mirror u) (mirror u'))) :
    CellCert.fullSecondSq H' = CellCert.fullSecondSq H := by
  simp only [CellCert.fullSecondSq, EuclideanSpace.real_norm_sq_eq, second_conj hH, Fin.sum_univ_three, sgn]
  simp

theorem curlGrad_mirror {H' H : Space →L[ℝ] Space →L[ℝ] Space}
    (hH : ∀ u u', H' u u' = mirror (H (mirror u) (mirror u'))) :
    curlGradSq H' = curlGradSq H := by
  simp only [curlGradSq, second_conj hH, Fin.sum_univ_three, sgn, permSign]
  simp
  ring

theorem entryInner_mirror {G' G A' A : Space →L[ℝ] Space} (hG : ∀ u, G' u = mirror (G (mirror u)))
    (hA : ∀ u, A' u = mirror (A (mirror u))) : entryInner G' A' = entryInner G A := by
  have e : ∀ M : Space →L[ℝ] Space, ∀ b : Fin 3, M (unitVector b) = WithLp.toLp 2 (fun a => entry M a b) := by
    intro M b; ext a; simp [entry]
  simp only [entryInner, inner_eq_sum]
  simp only [show ∀ (M : Space →L[ℝ] Space) (a b : Fin 3), M (unitVector b) a = entry M a b from fun _ _ _ => rfl,
    entry_conj hG, entry_conj hA, Fin.sum_univ_three, sgn]
  simp

theorem jForm_mirror {S' S Gm' Gm G' G : Space →L[ℝ] Space} {v' v : Space}
    (hS : ∀ u, S' u = mirror (S (mirror u))) (hGm : ∀ u, Gm' u = -mirror (Gm (mirror u)))
    (hG : ∀ u, G' u = mirror (G (mirror u))) (hv : v' = mirror v) :
    jForm S' Gm' G' v' = jForm S Gm G v := by
  simp only [jForm, inner_eq_sum, CellCert.apply_sum S', CellCert.apply_sum Gm', CellCert.apply_sum S, CellCert.apply_sum Gm, CellCert.curl_apply,
    entry_conj hS, entry_conj_neg hGm, entry_conj hG, hv, mirror_apply, Fin.sum_univ_three, sgn, permSign]
  simp
  ring


def heightPlane : Submodule ℝ Space where
  carrier := {y | y 2 = 0}
  add_mem' := by intro a b ha hb; simp_all
  zero_mem' := by simp
  smul_mem' := by intro r a ha; simp_all

theorem mem_heightPlane (y : Space) : y ∈ heightPlane ↔ y 2 = 0 := Iff.rfl

theorem ae_height_ne : ∀ᵐ y : Space ∂volume, cylHeight y ≠ 0 := by
  have hs : heightPlane ≠ ⊤ := by
    intro h
    have hm : unitVector 2 ∈ heightPlane := h ▸ Submodule.mem_top
    rw [mem_heightPlane] at hm
    simp [unitVector] at hm
  have h0 := Measure.addHaar_submodule volume heightPlane hs
  rw [ae_iff]
  refine measure_mono_null (fun y hy => ?_) h0
  rw [SetLike.mem_coe, mem_heightPlane]
  simpa [cylHeight] using hy

end Breakdown.FracInternal.CellDensityModesMirror

namespace Breakdown.CellCert.CellAnalysis

open SteadyCert Assembly FracInternal.CellDensityModesMirror

def GradientMirrorStatement : Prop :=
  ∀ (m : ℕ) (v : Space → Space) (G : Space → (Space →L[ℝ] Space)) (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)),
    IsSecondOrderField m v G H →
      ∀ᵐ y ∂volume, (∀ u, G (mirror y) u = mirror (G y (mirror u))) ∧
        ∀ u u', H (mirror y) u u' = mirror (H y (mirror u) (mirror u'))

theorem densityMirror_of (hgm : GradientMirrorStatement) : DensityMirrorStatement := by
  intro α _ _ k N c hc K _ _ hmm _ x hx
  have hGH := hgm c.order x.1 x.2.1 x.2.2.1 hx.1
  have hv := hx.1.symmetric.2
  have hw := hc.base.weight_class.2
  refine ⟨?_, fun i => ?_⟩
  · filter_upwards [hGH, hv, ae_height_ne] with y hGHy hvy hy0 hyS
    obtain ⟨-, -, hSy, hGmy, hAP⟩ := hmm y hyS hy0
    simp only [CellSplit.localDensity]
    rw [fullSecond_mirror hGHy.2, curlGrad_mirror hGHy.2, curl_mirror hGHy.1, entrySq_mirror hGHy.1, hw y,
      jForm_mirror hSy hGmy hGHy.1 hvy]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [entryInner_mirror hGHy.1 (hAP i).1]
  · filter_upwards [hGH, ae_height_ne] with y hGHy hy0 hyS
    exact entryInner_mirror hGHy.1 ((hmm y hyS hy0).2.2.2.2 i).2

end Breakdown.CellCert.CellAnalysis
