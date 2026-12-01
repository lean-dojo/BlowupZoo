/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.AssemblyStatements
public import NavierStokes.Unforced.FracCell.MeshGaugeLinearParts
public import NavierStokes.Unforced.FracCell.MeshDataAffineModes

/-!
# The zero perturbation: the form value and the tree data vanish

The tree certificate is anchored at a base point, the zero perturbation, where the form value is at
most zero and all the tree data vanish. For an admissible tuple `x` whose fields are zero,
`Breakdown.CertCell.Assembly.BaseStateInternal.value_of_zero` gives `x.value D.coercivity ≤ 0` and
`Breakdown.CertCell.Assembly.BaseStateInternal.trueData_of_zero` gives `T.trueData x = 0`.
`Breakdown.CertCell.Assembly.treeState_holds` uses both for the base point in
`TreeStateFromInitial`.

## Motivation

The tree certificate of the cell layer compares the form value of a perturbation with a
quadratic form in finitely many numbers read off the perturbation. The comparison is anchored
at a base point, where the value is at most zero and all these numbers vanish. The conditions
on a tree entry force the base point to be the zero perturbation. This module proves what the
anchor needs. It serves the cell layer, which derives the coercive estimate of an extended
certificate from a cell system (question `unforced`).

## The idea

Put `v = 0`, `G = 0`, `H = 0`, `g = 0`, `κ = 0`, `F = 0` in each definition of the layer. The
Fourier modes in time and in the angle of the zero field vanish. So the density of each mode,
the stretch form and the half plane form `formPos` vanish, the row norm and the scalar part of
the form vanish, and the form value is `−formNeg ≤ 0`. The pressure field chosen for the tuple
is zero. Its potential is constant almost everywhere, so the potential minus its mean over the
unit ball vanishes almost everywhere, and so do its moments on the faces. The moments of the
zero field on faces, at corners and for the stream are zero. Hence the data of every cell
layout, the value of every key, every gauge coefficient and the vector of the true data vanish.

## Main results

* **all** `Breakdown.CertCell.Assembly.BaseStateInternal.value_of_zero`: for cell layer data
  `D`, a parameter `q` and an admissible tuple `x` with `x.v`, `x.G`, `x.H`, `x.κ`, `x.F` equal
  to zero, the form value `x.value D.coercivity` is at most zero.
* **all** `Breakdown.CertCell.Assembly.BaseStateInternal.trueData_of_zero`: for a tree entry `T`
  and an admissible tuple `x` whose six fields are zero, `T.trueData x = 0`.
* **all** `Breakdown.CertCell.Assembly.BaseStateInternal.chosenPressure_of_zero`: for such a
  tuple the field `chosenPressure D x` is zero.
* **all** `Breakdown.CertCell.Assembly.BaseStateInternal.headData_of_zero`,
  `Breakdown.CertCell.keyValue_of_zero` (in `NavierStokes.Unforced.CertCell.TopStatements`): the
  data of a cell layout and the value of each skeleton key vanish for the zero field tuple.
* **all** `Breakdown.CertCell.Assembly.BaseStateInternal.formPos_of_zero`,
  `Breakdown.CertCell.Assembly.BaseStateInternal.scalar_of_zero`: the form `formPos` and the
  scalar part `formScalarWith` vanish at the zero fields, for every parameter.

There are 20 further lemmas of the same kind: the modes, the label density, the stretch form,
the row norm, the time harmonics, the moments, the modes of a layout and the gauge coefficients
of the zero fields are zero, and the zero field is a gradient field.

## Relations

The potential of the zero field is handled with
`Breakdown.CellCert.CellFormula.MeshGaugeLinearPotential.potential_affine` and
`Breakdown.CellCert.CellFormula.MeshDataAffineModes.gradient_modes_affine` of the fractional
cell folder. `Breakdown.CertCell.Assembly.treeState_holds`
(`NavierStokes.Unforced.CertCell.AssemblyTreeState`) uses `value_of_zero` and `trueData_of_zero`
for the two statements about the base point in `Breakdown.CertCell.TreeStateFromInitial`.
`NavierStokes.Unforced.CertCell.AssemblyTreeStateHead` uses `moment_congr_ae`.

The module uses the shared lemmas `Breakdown.CertCell.headPressure_zero` of
`NavierStokes.Unforced.CertCell.TopStatements`, and `Breakdown.CellCert.CellFormula.moment_ae_congr`
of `NavierStokes.Unforced.FracCell.StatementDefsLemmas.CellFormula`.

## What stays open

Nothing: the lemmas are proved as stated. That the base point of a tree entry is the zero
tuple is the condition `base_zero` of `Breakdown.CertCell.Assembly.TreeRowConditions`, which a
cell system supplies.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace Breakdown

namespace CertCell

namespace Assembly

namespace BaseStateInternal

open CellCalculus

theorem labelDensity_of_zero {k : ℕ} {C : Type} {nE nM : ℕ} (D : CellLayerData k C nE nM) (q : Fin k → ℝ)
    (ι : ℤ × ℤ) (p : ℝ × ℝ) :
    D.labelDensity q (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) ι p = 0 := by
  unfold CellLayerData.labelDensity PieceWeights.modeTerm PieceWeights.modeDensity
  rw [modeVel_zero, Breakdown.CoerciveWeak.Internal.ZeroFlow.modeGrad_zero, Breakdown.CoerciveWeak.Internal.ZeroFlow.modeSecondDeriv_zero]
  simp [cnormSq, curlOfGrad, curlGradOfSecondDeriv]

theorem stretch_of_zero (W : ℝ → Space → Space) (HW : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space))
    (σ : ℝ) (y : Space) :
    CoerciveWeak.stretchFormWith W HW (fun _ _ => 0) (fun _ _ => 0) σ y = 0 := by
  simp [CoerciveWeak.stretchFormWith, curlVec]

theorem formPos_of_zero {k : ℕ} {C : Type} {nE nM : ℕ} (D : CellLayerData k C nE nM) (q : Fin k → ℝ) :
    D.formPos q (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) = 0 := by
  unfold CellLayerData.formPos CellLayerData.stretchPosMean
  simp [labelDensity_of_zero, stretch_of_zero]

theorem rows_of_zero {k : ℕ} (d : ExtendedCertificateData k) : d.rows (fun _ _ => (0 : Space)) = 0 := by
  simp [ExtendedCertificateData.rows, rowNorm, periodPairing]

theorem scalar_of_zero {k : ℕ} {C : Type} {nE nM : ℕ} (D : CellLayerData k C nE nM) (cκ : ℝ) (q : Fin k → ℝ) :
    D.formScalarWith cκ q (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) 0 (fun _ _ => 0) = 0 := by
  simp [CellLayerData.formScalarWith, rows_of_zero, vecNorm, pinValue, matInner]

/-- An admissible tuple `x` with `x.v`, `x.G`, `x.H`, `x.κ`, `x.F` equal to zero has form value
`x.value D.coercivity ≤ 0`. Here `D` is cell layer data and `x` is an admissible tuple of `D` at a
parameter `q` (`AdmissibleTuple D D.coercivity q`). -/
theorem value_of_zero {k : ℕ} {C : Type} {nE nM : ℕ} (D : CellLayerData k C nE nM) {q : Fin k → ℝ}
    (x : AdmissibleTuple D D.coercivity q) (hv : x.v = 0) (hG : x.G = 0) (hH : x.H = 0) (hκ : x.κ = 0)
    (hF : x.F = 0) : x.value D.coercivity ≤ 0 := by
  unfold AdmissibleTuple.value formValueWith
  rw [hv, hG, hH, hκ, hF]
  have h1 := formPos_of_zero (D.withFormCoercivity D.coercivity) q
  have h2 := scalar_of_zero D D.coercivity q
  simp only [Pi.zero_def] at h1 h2 ⊢
  rw [h1, h2]
  simp


open CellCalculus CellCert CellCert.CellAnalysis CellCert.CellFormula CellCert.CellCoordinates

/-- For an admissible tuple `x` of cell layer data `D` with `x.v`, `x.G`, `x.H`, `x.g`, `x.κ`, `x.F`
equal to zero, the field `chosenPressure D x` is zero. -/
theorem chosenPressure_of_zero {k : ℕ} {C : Type} {nE nM : ℕ} (D : CellLayerData k C nE nM) {q : Fin k → ℝ}
    (x : AdmissibleTuple D D.coercivity q) (hv : x.v = 0) (hG : x.G = 0) (hH : x.H = 0) (hg : x.g = 0)
    (hκ : x.κ = 0) (hF : x.F = 0) : chosenPressure D x = 0 := by
  funext σ y
  simp [chosenPressure, flipAverage, couplingField, secondDerivTrace, hv, hG, hH, hg, hκ, hF, CellCalculus.crossVec, curlVec,
    flipPoint]

theorem harmonicCos_of_zero {β : Type*} [NormedAddCommGroup β] [NormedSpace ℝ β] (ν : ℤ) :
    harmonicCos ν (0 : ℝ → Space → β) = 0 := by
  funext y
  simp [harmonicCos]

theorem harmonicSin_of_zero {β : Type*} [NormedAddCommGroup β] [NormedSpace ℝ β] (ν : ℤ) :
    harmonicSin ν (0 : ℝ → Space → β) = 0 := by
  funext y
  simp [harmonicSin]

theorem cosTuple_of_zero (ν : ℤ) : cosTuple ν 0 0 0 0 = ((0, 0, 0, 0, 0) : Assembly.FieldTuple 0) := by
  simp only [cosTuple, harmonicCos_of_zero]

theorem sinTuple_of_zero (ν : ℤ) : sinTuple ν 0 0 0 0 = ((0, 0, 0, 0, 0) : Assembly.FieldTuple 0) := by
  simp only [sinTuple, harmonicSin_of_zero]

section Layout

variable (L : CellLayout)

theorem headData_of_zero (d : L.Datum) : headData L ((0, 0, 0, 0, 0) : Assembly.FieldTuple 0) d = 0 := by
  rcases d with d | d | d | d | d | d | d | d
  · simp only [headData, CellLayout.trueData, Sum.elim_inl, CellCert.CellFormula.gradModeOf_of_zero]
    simp [CellBases.coef]
  · simp only [headData, CellLayout.trueData, Sum.elim_inl, Sum.elim_inr, CellCert.CellFormula.velMode_of_zero]
    simp [CellBases.coef]
  · simp only [headData, CellLayout.trueData, Sum.elim_inl, Sum.elim_inr, CellCert.CellFormula.velMode_of_zero, CellCert.CellFormula.gradModeOf_of_zero,
      CellCert.CellFormula.moment_of_zero]
  · simp only [headData, CellLayout.trueData, Sum.elim_inl, Sum.elim_inr, CellCert.CellFormula.gradModeOf_of_zero, CellCert.CellFormula.secondModeOf_of_zero,
      CellCert.CellFormula.moment_of_zero, ite_self]
  · simp only [headData]
    rw [CellCert.CellFormula.moment_ae_congr _ _ _ _ (headPressure_zero L _), CellCert.CellFormula.pressureGradMode_of_zero, CellCert.CellFormula.pressureGradMode_of_zero,
      CellCert.CellFormula.moment_of_zero]
  · simp only [headData, CellLayout.trueData, Sum.elim_inl, Sum.elim_inr, CellCert.CellFormula.velMode_of_zero, CellCert.CellFormula.gradModeOf_of_zero,
      CellCert.CellFormula.secondModeOf_of_zero]
    simp [cornerMoment]
  · simp only [headData, CellLayout.trueData, Sum.elim_inl, Sum.elim_inr, CellCert.CellFormula.velMode_of_zero, CellCert.CellFormula.gradModeOf_of_zero]
    simp [heightStripMoment]
  · simp only [headData, CellLayout.trueData, Sum.elim_inr, CellLayout.extraValue, CellCert.CellFormula.velMode_of_zero,
      CellCert.CellFormula.gradModeOf_of_zero]
    simp [heightStripMoment, radialStripMoment]

end Layout

theorem headHarmonic_of_zero (L : CellLayout) (ν : ℤ) (d : L.Datum) : headHarmonic L ν 0 0 0 0 d = 0 := by
  simp only [headHarmonic, cosTuple_of_zero, sinTuple_of_zero, headData_of_zero, mul_zero, add_zero]

theorem keyHarmonic_of_zero (L : CellLayout) (ν : ℤ) (key : SkeletonKey) : keyHarmonic L ν 0 0 0 0 key = 0 := by
  simp only [keyHarmonic, cosTuple_of_zero, sinTuple_of_zero, keyValue_of_zero, mul_zero, add_zero]

section Tree

variable {k : ℕ} {C : Type} {nE nM : ℕ} {D : CellLayerData k C nE nM} {R : CellCalculusEntry D}

theorem fieldGauge_of_zero (T : TreeEntry D R) (c : Fin T.gauge.count) : T.fieldGauge c 0 0 0 0 = 0 := by
  simp [TreeEntry.fieldGauge, keyHarmonic_of_zero]

/-- The true data of a tree entry vanish at an admissible tuple whose six fields are zero. The proof
first shows that the chosen pressure of such a tuple is zero (`chosenPressure_of_zero`) and then
goes through the kinds of coordinates: the cell coordinates vanish by `headHarmonic_of_zero`, the
key coordinates by `keyHarmonic_of_zero`, both with `fieldGauge_of_zero`, and the multipliers
because `x.κ = 0`. -/
theorem trueData_of_zero (T : TreeEntry D R) {q : Fin k → ℝ} (x : AdmissibleTuple D D.coercivity q)
    (hv : x.v = 0) (hG : x.G = 0) (hH : x.H = 0) (hg : x.g = 0) (hκ : x.κ = 0) (hF : x.F = 0) :
    T.trueData x = 0 := by
  funext a
  have hP := chosenPressure_of_zero D x hv hG hH hg hκ hF
  simp only [TreeEntry.trueData, TreeEntry.fieldData, hP, hv, hG, hH, hκ]
  rcases h1 : T.evalCell a with _ | ⟨K, d⟩
  · rcases h2 : T.evalKappa a with _ | i
    · rcases h3 : T.skelKey a with _ | ⟨ι, key⟩
      · simp
      · simp [TreeEntry.fieldKey, keyHarmonic_of_zero, fieldGauge_of_zero]
    · simp
  · simp [TreeEntry.fieldShifted, TreeEntry.fieldHead, headHarmonic_of_zero, fieldGauge_of_zero]

end Tree

end BaseStateInternal

end Assembly

end CertCell

end Breakdown
