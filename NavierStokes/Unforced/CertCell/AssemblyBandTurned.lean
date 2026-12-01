/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.AssemblyStatements
public import NavierStokes.Unforced.FracCell.AngularMode
public import NavierStokes.Unforced.FracCell.CircleWeak
import PDE.Analysis.MeasureTheory.AlmostEverywhere

/-!
# The azimuthal derivative of a mode is the turn matrix applied to its velocity

For a field with the angular dependence `e^{inθ}`, `r` times the azimuthal derivative is the matrix
`turnMatrix n` applied to the velocity components in the rotating frame.
`Breakdown.CertCell.Assembly.bandProfileTurned_holds` proves this relation,
`BandProfileTurnedHolds`, for the band modes of a perturbation at almost every point of each cell of
a cell mesh, from two hypotheses. They are that every perturbation is a field of second order of
period one, and `HarmonicLiftStatement`. `NavierStokes.Unforced.CertCell.CellLayerClosed` supplies
both and obtains `Breakdown.CertCell.bandProfileTurned_closed`.

## Motivation

The calculus on one cell eliminates variables with the help of a linear relation inside the
band profile of a mode: the derivative in the azimuthal direction is not independent of the
velocity. This module proves the relation for the true fields of a perturbation. It serves
the coercive clause in the cell layer (question `unforced`), chain cell.

## The idea

In the frame that rotates about the axis, a field with the angular dependence `e^{inθ}` has
the azimuthal derivatives `(1/r)(in v_r - v_θ)`, `(1/r)(in v_θ + v_r)` and `(1/r) in v_z`.
The matrix of this linear map of `(v_r, v_θ, v_z)` is `turnMatrix n`. For a field that is
locally of second order, the relation holds for the angular modes almost everywhere. A mode
of a perturbation in time and angle is the combination `cos + i sin` of the angular modes of
its two harmonics in time, which are local fields of second order.

## Main results

* **all** `Breakdown.CertCell.Assembly.bandProfileTurned_holds`: from the two hypotheses that
  every perturbation is a field of second order of period one and that
  `HarmonicLiftStatement` holds, the proposition `BandProfileTurnedHolds`. For a cell mesh,
  a cell `K`, a tuple with `IsCellTuple` and a mode `ι` of `D.mesh.band K`: at almost every
  point `p = (r, z)` of the rectangle and for each `a`, `r` times the entry `(a, 1)` of the
  gradient mode is `∑_b turnMatrix (labelAzimuth D.azimuthOrder ι) a b` times the entry `b`
  of the velocity mode.
* **all** `Breakdown.CertCell.Assembly.TurnedProfile.angular_local`: the three relations for
  the angular modes of a field that is locally of second order, at almost every point with
  `r > 0`.

These are all the declarations of the module.

## Relations

`Breakdown.CertCell.Assembly.IsBandTurned` and `Breakdown.CertCell.Assembly.turnMatrix` are
defined in `NavierStokes.Unforced.CertCell.AssemblyStatements` and
`NavierStokes.Unforced.CertCell.StatementDefs`. The module uses the angular modes of
`NavierStokes.Unforced.FracCell.AngularMode` and `NavierStokes.Unforced.FracCell.CircleWeak`.
`NavierStokes.Unforced.CertCell.CellLayerClosed` supplies the two hypotheses and obtains
`Breakdown.CertCell.bandProfileTurned_closed`.

The module uses the shared lemma `PDE.Analysis.ae_fst_ne_zero` of
`PDE.Analysis.MeasureTheory.AlmostEverywhere`.

## What stays open

The two hypotheses of the theorem are proved in other modules of the folder. Nothing else is
assumed.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory
open scoped ContDiff

noncomputable section

namespace Breakdown

namespace CertCell

namespace Assembly

open SteadyCert CellCert.CellAnalysis CellCert.CellFormula CellCalculus CellCert.CellEnergy

namespace TurnedProfile

open CellCert.CellFormula.Internal.AngularMode in
/-- The angular modes of a field `(v, G, H)` that is locally of second order satisfy three relations
at almost every `p = (r, z)` with `r > 0`. They are `r * gradMode m n G 0 1 p = i a v₀ - v₁`,
`r * gradMode m n G 1 1 p = i a v₁ + v₀` and `r * gradMode m n G 2 1 p = i a v₂`. Here
`a = azimuth m n` and `vₗ = modeVec m n v r z l`. -/
theorem angular_local (m : ℕ) (v : Space → Space) (G : Space → (Space →L[ℝ] Space))
    (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)) (hs : LocalField.IsLocalSecondOrderField v G H) (n : ℤ) :
    ∀ᵐ p : ℝ × ℝ ∂volume, 0 < p.1 →
      (p.1 : ℂ) * gradMode m n G 0 1 p =
          ((azimuth m n : ℂ) * Complex.I) * modeVec m n v p.1 p.2 0 - modeVec m n v p.1 p.2 1 ∧
      (p.1 : ℂ) * gradMode m n G 1 1 p =
          ((azimuth m n : ℂ) * Complex.I) * modeVec m n v p.1 p.2 1 + modeVec m n v p.1 p.2 0 ∧
      (p.1 : ℂ) * gradMode m n G 2 1 p = ((azimuth m n : ℂ) * Complex.I) * modeVec m n v p.1 p.2 2 := by
  have locv : LocallyIntegrable v volume := hs.velocity_six.locallyIntegrable (by norm_num)
  have locG := loc_col hs.measurable_gradient hs.gradient_two
  have locf : ∀ l, LocallyIntegrable (fc v l) volume := fun l => loc_inner locv (unitVector l)
  have locg : ∀ l, LocallyIntegrable (gc G l) volume := by
    intro l
    unfold gc
    refine locallyIntegrable_finsetSum Finset.univ fun i _ => ?_
    exact locallyIntegrable_iff.2 fun K hK =>
      ((loc_inner (locG i) (unitVector l)).integrableOn_isCompact hK).smul_const _
  have hweak : ∀ l, ∀ φ : Space → ℝ, IsTestScalar φ → ∀ j : Fin 3,
      ∫ y, fderiv ℝ φ y (unitVector j) * fc v l y = -∫ y, φ y * inner ℝ (gc G l y) (unitVector j) := by
    intro l φ hφ j
    have hw := hs.weak_gradient φ hφ j
    have hcont : Continuous (fun y => fderiv ℝ φ y (unitVector j)) :=
      (hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const
    have hsupp : HasCompactSupport (fun y => fderiv ℝ φ y (unitVector j)) :=
      (hφ.2.fderiv (𝕜 := ℝ)).comp_left (g := fun L : Space →L[ℝ] ℝ => L (unitVector j)) (by simp)
    have hi1 := locv.integrable_smul_left_of_hasCompactSupport hcont hsupp
    have hi2 := (locG j).integrable_smul_left_of_hasCompactSupport hφ.1.continuous hφ.2
    set L : Space →L[ℝ] ℝ := innerSL ℝ (unitVector l)
    calc ∫ y, fderiv ℝ φ y (unitVector j) * fc v l y
        = ∫ y, L (fderiv ℝ φ y (unitVector j) • v y) := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
          simp [L, fc, innerSL_apply_apply, real_inner_comm]
      _ = L (∫ y, fderiv ℝ φ y (unitVector j) • v y) := L.integral_comp_comm hi1
      _ = -L (∫ y, φ y • G y (unitVector j)) := by rw [hw, map_neg]
      _ = -∫ y, L (φ y • G y (unitVector j)) := by rw [L.integral_comp_comm hi2]
      _ = -∫ y, φ y * inner ℝ (gc G l y) (unitVector j) := by
          congr 1
          refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
          simp only [gc_inner]
          simp [L, innerSL_apply_apply, real_inner_comm, unitVector]
  have hK := fun l => circleWeak (fc v l) (gc G l) (locf l) (locg l) (hweak l)
  have hk : azimuth m n = ((n * m : ℤ) : ℝ) := by
    simp [azimuth]
  have hint := Filter.eventually_all.2 fun l => (hK l).1
  have hid := Filter.eventually_all.2 fun a => Filter.eventually_all.2 fun l =>
    (hK l).2 (wt (azimuth m n) a l) (wt_smooth _ a l) (hk ▸ wt_periodic _ a l)
  filter_upwards [hint, hid] with p h1 h2 hr
  obtain ⟨r, z⟩ := p
  exact point m n v G r z (fun l => (h1 l hr).1) (fun l => (h1 l hr).2) (fun a l => h2 a l hr)

end TurnedProfile

/-- If every perturbation is a field of second order of period one (`IsPeriodicSecondOrder`) and
`HarmonicLiftStatement` holds, then `BandProfileTurnedHolds`. That is, for a cell mesh, a cell `K`,
a tuple with `IsCellTuple` and a mode `ι` of `D.mesh.band K`: at almost every `p = (r, z)` of the
rectangle and for each `a`, `r` times the entry `(a, 1)` of the gradient mode is
`∑_b turnMatrix (labelAzimuth D.azimuthOrder ι) a b` times the entry `b` of the velocity mode.
`HarmonicLiftStatement` writes the modes `harmonicMode ν n` of such a field with the angular modes
of its cosine and sine harmonics in time, which are local fields of second order. -/
theorem bandProfileTurned_holds
    (hP : ∀ (Γ : Set Symmetry) (P : ℝ) (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
      (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (g : ℝ → Space → Space),
      IsPerturbation Γ P v G H g → IsPeriodicSecondOrder v G H)
    (hL : HarmonicLiftStatement) : BandProfileTurnedHolds := by
  intro k C nE nM D hM K q v G H g κ F Pg ht ι _
  have hv := hP _ _ v G H g ht.perturbation
  have hmode : harmonicMode (labelTime ι) ι.1 = ι := by
    ext
    · rfl
    · simp only [harmonicMode, labelTime]
      omega
  have heven : Even (ι.1 + labelTime ι) := ⟨ι.2, by simp only [labelTime]; ring⟩
  obtain ⟨hc, hs, hlift⟩ := hL D.azimuthOrder v G H hv (labelTime ι)
  have hA := hlift ι.1 heven
  rw [hmode] at hA
  have hC := TurnedProfile.angular_local D.azimuthOrder _ _ _ hc ι.1
  have hS := TurnedProfile.angular_local D.azimuthOrder _ _ _ hs ι.1
  have hpos : ∀ᵐ p ∂(volume.restrict (D.mesh.box K).rect), 0 < p.1 := by
    filter_upwards [ae_restrict_of_ae ae_fst_ne_zero,
      ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with p hne hp
    exact lt_of_le_of_ne ((hM.box_valid K).r_order.1.trans hp.1.1) (Ne.symm hne)
  filter_upwards [ae_restrict_of_ae hA, ae_restrict_of_ae hC, ae_restrict_of_ae hS, hpos] with p h1 h2 h3 h4
  obtain ⟨hv1, hg1, -⟩ := h1 h4
  obtain ⟨c0, c1, c2⟩ := h2 h4
  obtain ⟨s0, s1, s2⟩ := h3 h4
  have hk : ((labelAzimuth D.azimuthOrder ι : ℤ) : ℂ) = (azimuth D.azimuthOrder ι.1 : ℂ) := by
    simp [labelAzimuth, azimuth]
  intro a
  fin_cases a
  · simp [bandProfile, pairVec, gradArray, velArray, Fin.sum_univ_three, turnMatrix, hk]
    rw [hg1, hv1, hv1]
    linear_combination c0 + Complex.I * s0
  · simp [bandProfile, pairVec, gradArray, velArray, Fin.sum_univ_three, turnMatrix, hk]
    rw [hg1, hv1, hv1]
    linear_combination c1 + Complex.I * s1
  · simp [bandProfile, pairVec, gradArray, velArray, Fin.sum_univ_three, turnMatrix, hk]
    rw [hg1, hv1]
    linear_combination c2 + Complex.I * s2

end Assembly

end CertCell

end Breakdown
