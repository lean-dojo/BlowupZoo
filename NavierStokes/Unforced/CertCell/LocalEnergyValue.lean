/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.LocalFieldDefs2
public import NavierStokes.Unforced.FracCell.EnergyAssembly

/-!
# The energy form of a cell, evaluated on mode data, is the sum of the energies of the modes

The energy form of a cell is a matrix on the vector of cell data, built from the radial, height and
angular forms of every mode with weights for strain and vorticity.
`Breakdown.CertCell.LocalField.localEnergyValue_of` shows that its value on mode data is the
weighted sum of the energies of the modes (`LocalEnergyValueStatement`), given the three component
statements. `NavierStokes.Unforced.CertCell.HarmonicEnergyValueClosed` applies it to
`localComponentRadial`, `localComponentHeight` and `localComponentAngular`.

## Motivation

The energy form of a cell is a matrix on the finite vector of cell data, built from the
radial, height and angular forms of every mode, every entry of the gradient and every curl
component, with weights for the strain and for the vorticity. The cell layer needs to know
that its value on the data of a field is the weighted sum of the energies of the modes of
that field. The module proves this from the three component statements, the proposition
`LocalEnergyValueStatement`. It serves the cell calculus of the cell layer (question
`unforced`).

## The idea

The component form for coefficients `C` is the sum of the radial, the height and the
angular form, so its value on mode data is the sum of the three energies of the combination
`∑ C_{ab} F_{ab}`. The energy form is a sum over the modes of the strain weight times the
component forms of the nine unit arrays plus the vorticity weight times the component forms
of the three curl arrays. The value of a form is additive and homogeneous in the form. The
combination for a unit array is the entry `F_{ab}`, and for a curl array it is the curl
component.

## Main results

* **all** `Breakdown.CertCell.LocalField.localEnergyValue_of`: the three propositions
  `LocalComponentRadialStatement`, `LocalComponentHeightStatement` and
  `LocalComponentAngularStatement` imply `LocalEnergyValueStatement`. The conclusion: for
  mode data on a valid cell box with valid bases, `1 ≤ q`, `q + 1 ≤ Q`, and weights `ew`,
  `vw`, the value of `energyForm K B I m ew vw 0` at `u` is the sum over the modes `n` of
  `ew n` times the sum over `(a, b)` of the radial, height and angular energies of
  `F_{ab}`, plus `vw n` times the sum over `i` of the same energies of the curl components.
* **all** `Breakdown.CertCell.LocalField.Internal.EnergyValue.component_value`: the value of
  `componentForm K B I m n C` at `u` is the sum of the three energies of the combination.
* **general lemma** `Breakdown.CertCell.LocalField.Internal.EnergyValue.modeSum_unit`,
  `Breakdown.CertCell.LocalField.Internal.EnergyValue.modeSum_curl`: the combination for a
  unit array is one entry; for a curl array it is the curl component.

## Relations

The forms and the additivity of their values come from
`NavierStokes.Unforced.FracCell.EnergyAssembly`. The statements are defined in
`NavierStokes.Unforced.CertCell.LocalFieldDefs2`. The theorem is used in
`NavierStokes.Unforced.CertCell.HarmonicEnergyValueClosed`, with the theorems of
`NavierStokes.Unforced.CertCell.LocalComponentRadial`,
`NavierStokes.Unforced.CertCell.LocalComponentHeight` and
`NavierStokes.Unforced.CertCell.LocalComponentAngular`.

## What stays open

The three component statements are hypotheses here; the three modules named above prove
them.
-/

@[expose] public section

open MeasureTheory Matrix

noncomputable section

namespace Breakdown.CertCell.LocalField

open SteadyCert CellCert CellCert.Assembly CellCert.CellAnalysis CellCert.CellFormula CellCert.CellEnergy
open CellCert.CellEnergy.EnergyAssemblyInternal

namespace Internal.EnergyValue

theorem modeSum_unit (a b : Fin 3) (F : Fin 3 → Fin 3 → ℝ × ℝ → ℂ) : modeSum (unitArray a b) F = F a b := by
  funext p
  exact CellCert.CellEnergy.sum_unitArray_mul a b (fun a' b' => F a' b' p)

theorem modeSum_curl (i : Fin 3) (F : Fin 3 → Fin 3 → ℝ × ℝ → ℂ) :
    modeSum (curlArray i) F = fun p => curlComp (fun a b => F a b p) i := by
  funext p
  exact CellCert.CellEnergy.sum_curlArray_mul i (fun a b => F a b p)

/-- If the three component statements hold, the value of `componentForm K B I m n C` at mode data
`u` is the sum of three energies of `∑ C_{ab} F_{ab}`. The statements are
`LocalComponentRadialStatement`, `LocalComponentHeightStatement` and
`LocalComponentAngularStatement`, and the energies are the radial, the height and the angular energy
of the combination of the entries `F n a b`. Here `u` satisfies `IsModeData m K B I F T u` on a
valid cell box with valid bases, `1 ≤ q` and `q + 1 ≤ Q`. -/
theorem component_value (hR : LocalComponentRadialStatement) (hH : LocalComponentHeightStatement)
    (hA : LocalComponentAngularStatement) {D : Type} [Fintype D] [DecidableEq D] {modes : Finset ℤ} {Q q : ℕ}
    (m : ℕ) (K : CellBox) (B : CellBases) (I : LowIndex D modes Q q) (F : modes → Fin 3 → Fin 3 → ℝ × ℝ → ℂ)
    (T : modes → Fin 3 → Fin 3 → Fin 3 → ℝ × ℝ → ℂ) (u : D → ℂ) (hK : IsCellBox K) (hB : IsCellBases K B)
    (hq : 1 ≤ q) (hQ : q + 1 ≤ Q) (hM : IsModeData m K B I F T u) (n : modes) (C : Fin 3 → Fin 3 → ℂ) :
    quadFormValue (componentForm K B I m n C) u =
      K.radialEnergy Q q (modeSum C (F n)) (modeSum C (fun a b => T n a b 0))
        + K.heightEnergy Q q (modeSum C (F n)) (modeSum C (fun a b => T n a b 2))
        + K.angularEnergy Q (modeSum C (fun a b p => (p.1 : ℂ) * T n a b 1 p)) := by
  rw [← hR m K B I F T u hK hB hq hQ hM n C, ← hH m K B I F T u hK hB hq hQ hM n C,
    ← hA m K B I F T u hK hB hq hQ hM n C]
  unfold componentForm
  simp only [CellCert.CellFormula.value_add]
  ring

end Internal.EnergyValue

open Internal.EnergyValue in
/-- The three propositions `LocalComponentRadialStatement`, `LocalComponentHeightStatement` and
`LocalComponentAngularStatement` imply `LocalEnergyValueStatement`. The conclusion: for mode data on
a valid cell box with valid bases, `1 ≤ q`, `q + 1 ≤ Q`, and weights `ew`, `vw`, the value of
`energyForm K B I m ew vw 0` at `u` is the sum over the modes `n` of `ew n` times the sum over
`(a, b)` of the radial, height and angular energies of `F_{ab}`, plus `vw n` times the sum over `i`
of the same energies of the curl components. -/
theorem localEnergyValue_of (hR : LocalComponentRadialStatement) (hH : LocalComponentHeightStatement)
    (hA : LocalComponentAngularStatement) : LocalEnergyValueStatement := by
  intro D _ _ modes Q q m K B I F T u hK hB hq hQ hM ew vw
  unfold energyForm
  rw [value_sum]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  rw [value_sub, CellCert.CellFormula.value_add, value_smul, value_smul, value_smul, value_sum, value_sum]
  simp only [value_sum, component_value hR hH hA m K B I F T u hK hB hq hQ hM, modeSum_unit, modeSum_curl,
    zero_mul, sub_zero]

end Breakdown.CertCell.LocalField
