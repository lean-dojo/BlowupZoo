/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.StEnergyProof
public import NavierStokes.Unforced.FracCell.StatementDefsLemmas.CellFormula

/-!
# The energy matrix of a cell equals the energy term of the field

## Motivation

The energy term of a cell is a weighted sum, over the resolved modes, of the strain energy,
of the vorticity energy and of a correction for the top degrees. Each is represented by a
matrix on the data vector of the field. Does the sum of the matrices represent the energy
term? This module adds the parts. It serves the analogue with fractional dissipation, in the
bound of one cell; the cell layer of the unforced equations also reaches it
(question `unforced`).

## The idea

The value `Re(u* Φ u)` of a matrix `Φ` at a vector `u` is additive in `Φ` and homogeneous for
real factors. The strain energy of a mode is the sum over the nine components of the radial,
height and angular energies; the vorticity energy is the same sum for the three components of
the curl. Both are instances of one identity for a constant array `C`, with `C` a unit array
or the array of a component of the curl. The three parts of that identity and the identity
for the top degrees are the hypotheses.

## Main results

* **all** `Breakdown.CellCert.CellEnergy.energyForm_of`: the propositions
  `ComponentRadialStatement`, `ComponentHeightStatement`, `ComponentAngularStatement` and
  `TopFormStatement` imply `EnergyFormStatement`: in an energy setting, the value at `u` of the
  energy matrix of the cell equals the energy term of the field.
* **all** `Breakdown.CellCert.CellEnergy.EnergyAssemblyInternal.component_value`: from the
  first three propositions, the value of the component matrix of an array `C` is the sum of
  the radial, height and angular energies of the fields of `C`.
* **general lemma** `Breakdown.CellCert.CellFormula.value_add` (in
  `NavierStokes.Unforced.FracCell.StatementDefsLemmas.CellFormula`),
  `Breakdown.CellCert.CellEnergy.EnergyAssemblyInternal.value_sub`,
  `Breakdown.CellCert.CellEnergy.EnergyAssemblyInternal.value_smul`,
  `Breakdown.CellCert.CellEnergy.EnergyAssemblyInternal.value_sum`: the value of a matrix at a
  vector is additive in the matrix and homogeneous for real factors.

The module has 9 further declarations: the fields of a unit array and of a curl array.

## Relations

The propositions are defined in `NavierStokes.Unforced.FracCell.StEnergyProof`. The hypotheses
are proved by `Breakdown.CellCert.CellEnergy.componentRadial`,
`Breakdown.CellCert.CellEnergy.componentHeight`,
`Breakdown.CellCert.CellEnergy.componentAngular_of` and
`Breakdown.CellCert.CellEnergy.topForm_holds`. The result is used by
`NavierStokes.Unforced.FracCell.CellAnalysisAssembly`; the lemmas on values are used by
`NavierStokes.Unforced.CertCell.LocalEnergyValue`.

The module uses the shared lemmas `Breakdown.CellCert.CellEnergy.sum_unitArray_mul` and
`Breakdown.CellCert.CellEnergy.sum_curlArray_mul` of
`NavierStokes.Unforced.FracCell.StatementDefsLemmas.Core`.

## What stays open

The theorem has four propositions as hypotheses, each proved in its own module. Nothing else
is assumed.
-/

@[expose] public section

open MeasureTheory Matrix

noncomputable section

namespace Breakdown.CellCert.CellEnergy

open CellAnalysis CellFormula SteadyCert Assembly

namespace EnergyAssemblyInternal

variable {D : Type} [Fintype D] [DecidableEq D]

theorem value_sub (A B : Matrix D D ℂ) (u : D → ℂ) :
    quadFormValue (A - B) u = quadFormValue A u - quadFormValue B u := by
  unfold quadFormValue
  rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re]

theorem value_smul (r : ℝ) (A : Matrix D D ℂ) (u : D → ℂ) :
    quadFormValue ((r : ℂ) • A) u = r * quadFormValue A u := by
  unfold quadFormValue
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]

def valueHom (u : D → ℂ) : Matrix D D ℂ →+ ℝ :=
  AddMonoidHom.mk' (fun A => quadFormValue A u) (fun A B => CellFormula.value_add A B u)

theorem value_sum {ι : Type} (s : Finset ι) (f : ι → Matrix D D ℂ) (u : D → ℂ) :
    quadFormValue (∑ i ∈ s, f i) u = ∑ i ∈ s, quadFormValue (f i) u :=
  map_sum (valueHom u) f s

theorem strain_unit (m : ℕ) (n : ℤ) (G : Space → (Space →L[ℝ] Space)) (a b : Fin 3) :
    strainField m n G (unitArray a b) = gradMode m n G a b := by
  funext p
  exact sum_unitArray_mul a b (fun a' b' => gradMode m n G a' b' p)

theorem radial_unit (m : ℕ) (n : ℤ) (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)) (a b : Fin 3) :
    radialField m n H (unitArray a b) = radialGradMode m n H a b := by
  funext p
  exact sum_unitArray_mul a b (fun a' b' => radialGradMode m n H a' b' p)

theorem height_unit (m : ℕ) (n : ℤ) (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)) (a b : Fin 3) :
    heightField m n H (unitArray a b) = heightGradMode m n H a b := by
  funext p
  exact sum_unitArray_mul a b (fun a' b' => heightGradMode m n H a' b' p)

theorem angular_unit (m : ℕ) (n : ℤ) (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)) (a b : Fin 3) :
    angularField m n H (unitArray a b) = angularGradMode m n H a b := by
  funext p
  exact sum_unitArray_mul a b (fun a' b' => angularGradMode m n H a' b' p)

theorem strain_curl (m : ℕ) (n : ℤ) (G : Space → (Space →L[ℝ] Space)) (i : Fin 3) :
    strainField m n G (curlArray i) = fun p => curlComp (fun a b => gradMode m n G a b p) i := by
  funext p
  exact sum_curlArray_mul i (fun a b => gradMode m n G a b p)

theorem radial_curl (m : ℕ) (n : ℤ) (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)) (i : Fin 3) :
    radialField m n H (curlArray i) = fun p => curlComp (fun a b => radialGradMode m n H a b p) i := by
  funext p
  exact sum_curlArray_mul i (fun a b => radialGradMode m n H a b p)

theorem height_curl (m : ℕ) (n : ℤ) (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)) (i : Fin 3) :
    heightField m n H (curlArray i) = fun p => curlComp (fun a b => heightGradMode m n H a b p) i := by
  funext p
  exact sum_curlArray_mul i (fun a b => heightGradMode m n H a b p)

theorem angular_curl (m : ℕ) (n : ℤ) (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)) (i : Fin 3) :
    angularField m n H (curlArray i) = fun p => curlComp (fun a b => angularGradMode m n H a b p) i := by
  funext p
  exact sum_curlArray_mul i (fun a b => angularGradMode m n H a b p)

theorem component_value (hR : ComponentRadialStatement) (hH : ComponentHeightStatement)
    (hA : ComponentAngularStatement) (α : ℝ) {k N : ℕ} (c : FracCellData k N) (K : CellBox) (B : CellBases)
    (S : CellScalars) {modes : Finset ℤ} {Q q : ℕ} (I : LowIndex D modes Q q) (v : Space → Space)
    (G : Space → (Space →L[ℝ] Space)) (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)) (u : D → ℂ)
    (hS : EnergySetting α c K B S I v G H u) (n : modes) (C : Fin 3 → Fin 3 → ℂ) :
    quadFormValue (componentForm K B I c.order n C) u =
      K.radialEnergy Q q (strainField c.order n G C) (radialField c.order n H C)
        + K.heightEnergy Q q (strainField c.order n G C) (heightField c.order n H C)
        + K.angularEnergy Q (angularField c.order n H C) := by
  rw [← hR α c K B S I v G H u hS n C, ← hH α c K B S I v G H u hS n C, ← hA α c K B S I v G H u hS n C]
  unfold componentForm
  simp only [CellFormula.value_add]
  ring

end EnergyAssemblyInternal

open EnergyAssemblyInternal in
theorem energyForm_of (hR : ComponentRadialStatement) (hH : ComponentHeightStatement)
    (hA : ComponentAngularStatement) (hT : TopFormStatement) : EnergyFormStatement := by
  intro α D _ _ k N c K B S modes Q q I v G H u hS
  have hm := hS.modes_eq
  have hQ := hS.degHigh_eq
  have hq := hS.degLow_eq
  subst hQ hq hm
  unfold energyForm CellScalars.energyTerm
  rw [value_sum, ← Finset.sum_coe_sort S.resolved]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  rw [value_sub, CellFormula.value_add, value_smul, value_smul, value_smul, value_sum, value_sum,
    hT α c K B S I v G H u hS n]
  simp only [value_sum, component_value hR hH hA α c K B S I v G H u hS, strain_unit, radial_unit,
    height_unit, angular_unit, strain_curl, radial_curl, height_curl, angular_curl]
  rfl

end Breakdown.CellCert.CellEnergy
