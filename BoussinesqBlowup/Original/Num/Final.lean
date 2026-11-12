/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Original.Num.UndressedRows
public import BoussinesqBlowup.Original.Num.DressedAssembly
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Data.NNRat.Floor
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Geometry.Euclidean.Volume.Basic
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.Height.Projectivization
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Topology.Sheaves.Init

/-!
# From certificates to the landing windows

The last step of the numerical half. `landingWindowsODE_of_certs` takes a sound smooth-step table,
checked undressed sub-boxes, one of which contains `ψ₀ c₀ = 0`, and checked dressed cells that cover
the `ψ₀ c₀` axis, and returns `LandingWindowsODE`, a statement about real solutions of real
differential equations that mentions no certificate. `landingWindowsW_of_dcerts` returns the dressed
windows alone, in the form `LandingWindowsW`. `BoussinesqBlowup.Outline` hands the windows to the
rest of the proof, and the data are supplied in `BoussinesqBlowup.Num.Cert.Final01`.

## How it works

The windows bound every real solution of the stage equation that starts at a point of the box, and
we prove them by enclosing the solutions in tubes. A tube is a chain of pieces over intervals of
slow time; on each piece every unknown lies between a lower and an upper wall, a polynomial with
integer coefficients on the scale `2^-60`. A solution that starts inside cannot leave if the field
points strictly inward wherever it touches a wall (`tube_invariant_piece`), so only this inflow
condition has to be checked, and `leafOK` checks it leaf by leaf with the interval evaluators
`evalI` and `evalD`. The smooth step has no closed form and is read from a certified table
(`TableSound`). The checks are decidable statements about integers and rationals, and the
generated modules under `BoussinesqBlowup.Num.Cert` prove them with `decide +kernel`, so the
kernel itself runs every computation.

## The step: the certificates

The second step of the construction proves the window bounds `BoussinesqBlowup.LandingWindowsODE`
of the reduced system by interval arithmetic checked in the kernel. The certificate data
themselves are generated modules in `BoussinesqBlowup.Num.Cert`, which this module does not
import; `BoussinesqBlowup.Num.Cert.Final01` applies the theorems below to them.

### Main results of the step

* `BoussinesqBlowup.Num.landingWindowsODE_of_certs`: `LandingWindowsODE` from a sound table of the
  smooth step (`BoussinesqBlowup.Num.TableSound`), checked undressed sub-boxes one of which
  contains `ψ₀ c₀ = 0`, and checked dressed cells that cover the `ψ₀ c₀` axis.
* `BoussinesqBlowup.Num.landingWindowsW_of_dcerts`: the dressed windows alone, in the form
  `BoussinesqBlowup.LandingWindowsW`, from the same table and dressed cells.
* `BoussinesqBlowup.Num.flatWindowsUndressedODE_of_certs` and
  `BoussinesqBlowup.Num.dressedGroups_of_certs`: the undressed windows from the sub-boxes, and the
  three dressed groups of windows from the dressed cells.
* `BoussinesqBlowup.Num.tube_invariant_piece`: the tube invariant. A continuous solution that
  starts strictly between two families of walls and moves strictly inward whenever it touches a
  wall stays between the walls on the whole interval.

### Place in the proof

The step uses the reduced system (`BoussinesqBlowup/ReducedSystem/`) for the equations and the
window statements, and `BoussinesqBlowup.Lit.FlatConstants` for the smooth step. Its result
`LandingWindowsODE` reaches the later steps through the Outline, which hands it to
`BoussinesqBlowup.theorem01''`.
-/

public section

noncomputable section
open Real Set

namespace BoussinesqBlowup.Num
open ReducedSystem

/-- All landing windows of the reduced equation, undressed and dressed, from a sound table, checked
sub-boxes one of which contains `ψ₀ c₀ = 0`, and checked dressed cells that cover the axis. -/
theorem landingWindowsODE_of_certs (tab : List HCell) (hs : TableSound tab)
    (lU : List SubBoxCert) (hlU : ∀ S ∈ lU, S.Valid tab) (hcovU : subBoxesCover lU = true)
    (lD : List DSubBoxCert) (hlD : ∀ S ∈ lD, S.Valid tab) (hcovD : dCellsCover lD = true) :
    LandingWindowsODE := by
  obtain ⟨hB, hSm, hR⟩ := dressedGroups_of_certs tab hs lD hlD hcovD
  exact ⟨flatWindowsUndressedODE_of_certs tab hs lU hlU hcovU, hB, hR, hSm⟩

/-- The windows in the form `LandingWindowsW`, from a sound table and checked dressed cells that
cover the axis. -/
theorem landingWindowsW_of_dcerts (tab : List HCell) (hs : TableSound tab)
    (lD : List DSubBoxCert) (hlD : ∀ S ∈ lD, S.Valid tab) (hcovD : dCellsCover lD = true) :
    LandingWindowsW := by
  obtain ⟨hB, hSm, hR⟩ := dressedGroups_of_certs tab hs lD hlD hcovD
  exact landingWindowsW_of_dressed hB hR hSm

end BoussinesqBlowup.Num
