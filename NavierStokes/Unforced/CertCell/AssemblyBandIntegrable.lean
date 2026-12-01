/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.AssemblyStatements
public import NavierStokes.Unforced.CertCell.LabelRowProfile
public import NavierStokes.Unforced.CertCell.HarmonicProfiles
public import NavierStokes.Unforced.CertCell.HarmonicPressureLift
public import NavierStokes.Unforced.CertCell.PeriodicSecondOrder
public import NavierStokes.Unforced.CertCell.SecondDerivEnergyIdentity
public import NavierStokes.Unforced.CertCell.VelocitySixthIntegral
public import NavierStokes.Unforced.CertCell.SixthPower

/-!
# The band profiles of a perturbation are square integrable on a cell

On one cell the calculus integrates squares of the band profile of a mode, its nine gradient and
three velocity entries. The main result is
`Breakdown.CertCell.Assembly.bandProfileIntegrable_holds`: for a cell mesh, a tuple with
`IsCellTuple` and a mode `ι` of the band, `r · ∑ⱼ |bandProfile D ι v G p j|²` is integrable on the
rectangle of the cell. `Breakdown.CertCell.cellResidualFromConditions_of` in
`NavierStokes.Unforced.CertCell.CellLayerResidualClosed` passes it to
`Breakdown.CertCell.Assembly.cellResidual_of_conditions`.

## Motivation

The calculus on one cell integrates quadratic expressions in the band profile of a mode: the
twelve complex numbers made of the mode of the gradient (nine) and of the velocity (three)
at a point of the half plane. These integrals must exist. This module proves it. It serves
the coercive clause in the cell layer (question `unforced`), chain cell.

## The idea

A perturbation is a field of second order of period one: velocity, gradient and second
derivative are measurable, and suitable norms over a period are finite. For such a field the
profile of a mode on the rectangle of a cell, which also contains second derivatives and the
pressure, is measurable and square integrable with the weight `r`. The band profile consists
of some components of that profile, so its weighted square is dominated.

## Main results

* **all** `Breakdown.CertCell.Assembly.bandProfileIntegrable_holds`: the proposition
  `BandProfileIntegrableHolds`. For cell layer data `D` with `IsCellMesh D.mesh`, every cell
  `K`, every tuple with `IsCellTuple` and every mode `ι` of `D.mesh.band K`: the components
  of `bandProfile D ι v G` are measurable on the rectangle of the cell, and
  `r · ∑ⱼ |bandProfile D ι v G p j|²` is integrable there.
* **general lemma** `Breakdown.CertCell.Assembly.Internal.BandIntegrable.pairVec_sq`,
  `Breakdown.CellCert.CellAnalysis.aesm_pairVec` (in
  `NavierStokes.Unforced.FracCell.StatementDefsLemmas.CellAnalysis`): the square sum of the twelve
  components is the square sum of the nine plus that of the three, and the components are measurable
  if the entries are.

These are all the declarations of the module.

## Relations

`Breakdown.CertCell.Assembly.bandProfile` and `Breakdown.CertCell.Assembly.BandSquareIntegrable`
are defined in `NavierStokes.Unforced.CertCell.AssemblyStatements`. The module uses the
profiles of `NavierStokes.Unforced.CertCell.LabelRowProfile`, the harmonic lifts of
`NavierStokes.Unforced.CertCell.HarmonicProfiles` and
`NavierStokes.Unforced.CertCell.HarmonicPressureLift`, and
`NavierStokes.Unforced.CertCell.PeriodicSecondOrder`. The result is used by
`NavierStokes.Unforced.CertCell.CellLayerResidualClosed`, as an input of
`Breakdown.CertCell.Assembly.cellResidual_of_conditions`.

## What stays open

Nothing: the proposition is proved for every cell mesh and every tuple with `IsCellTuple`.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace Breakdown.CertCell.Assembly

open CellCert CellCert.CellAnalysis CellCalculus

namespace Internal.BandIntegrable

theorem pairVec_sq (s : Fin 3 → Fin 3 → ℂ) (w : Fin 3 → ℂ) :
    ∑ j, ‖pairVec s w j‖ ^ 2 = ∑ a, cnormSq (s a) + cnormSq w := by
  simp [Fin.sum_univ_succ, pairVec, cnormSq]
  ring

end Internal.BandIntegrable

open Internal.BandIntegrable in
/-- The proposition `BandProfileIntegrableHolds`. For cell layer data `D` with `IsCellMesh D.mesh`,
every cell `K`, every tuple with `IsCellTuple` and every mode `ι` of `D.mesh.band K`: the components
of `bandProfile D ι v G` are measurable on the rectangle of the cell, and
`r · ∑ⱼ |bandProfile D ι v G p j|²` is integrable there. -/
theorem bandProfileIntegrable_holds : BandProfileIntegrableHolds := by
  intro k C nE nM D hM K q v G H g κ F Pg ht ι _
  have hV : Bridge.VelocitySixthIntegralHolds :=
    Bridge.velocitySixthIntegral ⟨_, sixthPowerGradientBound_four_thirds⟩
  have hP : IsPeriodicSecondOrder v G H :=
    periodicSecondOrder_of_perturbation hV Bridge.secondDerivEnergyIdentity _ _ v G H g ht.perturbation
  have hK : IsCellBox (D.mesh.box K) := hM.box_valid K
  obtain ⟨mV, mG, -, -⟩ :=
    CellCalculus.Internal.LabelRowProfile.profile_measurable _ hK D.azimuthOrder v G H Pg hP ht.pressure ι
  have hI := CellCalculus.Internal.LabelRowProfile.profile_integrable harmonicLift_holds
    harmonicPressureLift_holds _ hK D.azimuthOrder v G H Pg hP ht.pressure ι
  have hm : ∀ j, AEStronglyMeasurable (fun p => bandProfile D ι v G p j) (volume.restrict (D.mesh.box K).rect) :=
    fun j => CellCert.CellAnalysis.aesm_pairVec (s := fun p => gradArray D.azimuthOrder ι G p)
      (w := fun p => velArray D.azimuthOrder ι v p) mG mV j
  refine ⟨hm, hI.mono' (continuous_fst.aestronglyMeasurable.mul
    (Finset.aestronglyMeasurable_fun_sum _ fun j _ => (hm j).norm.pow 2)) ?_⟩
  filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with p hp
  have h0 : 0 ≤ p.1 := hK.r_order.1.trans hp.1.1
  have hc : ∀ {β : Type} [Fintype β] (x : β → ℂ), 0 ≤ cnormSq x := fun x =>
    Finset.sum_nonneg fun _ _ => by positivity
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h0 (Finset.sum_nonneg fun _ _ => by positivity))]
  refine mul_le_mul_of_nonneg_left ?_ h0
  rw [bandProfile, pairVec_sq]
  have h1 := hc (fun a => ∑ c : Fin 3, slopeAt D.azimuthOrder ι H a c c p)
  have h2 := hc (velArray D.azimuthOrder ι Pg p)
  linarith

end Breakdown.CertCell.Assembly
