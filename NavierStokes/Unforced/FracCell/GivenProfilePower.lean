/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.GivenProfilePowerField
public import NavierStokes.Unforced.FracCell.GivenProfilePowerModulus
public import NavierStokes.Unforced.FracCert.FreeExists
public import NavierStokes.Unforced.FracCert.LinearSolveCore

/-!
# The fractional Laplacian of the given profile exists as a square integrable field

## Motivation

The steady fractional certificate contains, for each parameter, a field `profilePower` and
asks that it is the fractional power `(-Δ)^α` of the approximate profile in the weak sense,
with values in `L²`. In the cell system this field is defined by a choice: a weak fractional
power of the given profile if one exists, and zero otherwise. This module proves that one
exists, so that the definition has the intended meaning. It serves the analogue with
fractional dissipation (question `unforced`), in the step from the cell system to the cell
certificate.

## The idea

`IsWeakFractionalPower α v P` says that `P ∈ L²` and `∫ ⟨P, φ⟩ = ∫ ⟨v, (-Δ)^α φ⟩` for all
smooth compactly supported `φ`. This relation is linear in `(v, P)` for fields `v` in `L⁶`.
The profile is a finite combination of chart fields. One chart field is `C¹`
(`NavierStokes.Unforced.FracCell.GivenProfileSmoothField`), and
`NavierStokes.Unforced.FracCell.GivenProfilePowerField` gives: it is in `L⁶` and has
a weak second derivative `H ∈ L²` with `∫ ‖H(y + h) - H(y)‖² dy ≤ C ‖h‖` for `‖h‖ ≤ 1`. By
`NavierStokes.Unforced.FracCell.GivenProfilePowerModulus` such a field has a weak fractional
power for `1 < α < 5/4`. The exponent is `α = 1 + ε` with `0 < ε < 1/8` for valid chart
parameters, so it is in this range.

## Main results

* **all** `Breakdown.CellCert.GivenFields.profile_power_of`: for valid profile data `D`,
  certificate data `d` with `IsProfileInstance D d` and `α = D.power`, for every
  `p ∈ box d.radius`: `IsWeakFractionalPower α (d.profile p) (d.profilePower p)`.
* **all** `Breakdown.FracInternal.ProfilePower.fieldOf_power_exists`: for valid chart
  parameters `P` and field data of order one, every chart field `fieldOf P D β` has a weak
  fractional power of exponent `1 + P.eps`.
* **general lemma** `Breakdown.FracInternal.ProfilePower.power_add`,
  `Breakdown.FracInternal.ProfilePower.power_sum`: for `1 < α < 3/2`, weak fractional powers
  of fields in `L⁶` add, and a finite combination of fields in `L⁶` that have weak
  fractional powers is in `L⁶` and has one.
* **general lemma** `Breakdown.FracInternal.ProfilePower.power_zero`: the zero field has the weak
  fractional power zero.

## Relations

The module uses `Breakdown.FracInternal.ProfilePower.fieldOf_second_modulus` and
`Breakdown.FracInternal.ProfilePower.fieldOf_memLp_six` of
`NavierStokes.Unforced.FracCell.GivenProfilePowerField`,
`Breakdown.FracInternal.fieldOf_contDiff` of
`NavierStokes.Unforced.FracCell.GivenProfileSmoothField`,
`Breakdown.FracInternal.ProfilePower.weakPower_of_secondModulus` of
`NavierStokes.Unforced.FracCell.GivenProfilePowerModulus`, and linearity lemmas of
`NavierStokes.Unforced.FracCert.FreeExists` and
`NavierStokes.Unforced.FracCert.LinearSolveCore`. `NavierStokes.Unforced.FracCell.FinalChain`
uses the end theorem to close `Breakdown.CellCert.FinalCellSystem.ProfilePowerOfStatement`.

## What stays open

Nothing inside the module. The field `d.profilePower p` is given by a choice and no formula
for it is proved; the statement is the weak identity. The hypothesis `α = D.power` restricts
the exponent to `1 + D.chart.eps`.
-/

@[expose] public section

open scoped ContDiff
open MeasureTheory

noncomputable section

namespace Breakdown

namespace FracInternal

namespace ProfilePower

open CellCert.GivenFields SteadyCert

theorem power_zero (α : ℝ) : IsWeakFractionalPower α (fun _ => (0 : Space)) (fun _ => 0) :=
  ⟨MemLp.zero', fun φ _ => by simp⟩

theorem power_add {α : ℝ} (h1 : 1 < α) (h2 : α < 3 / 2) {v u P Q : Space → Space}
    (hv : MemLp v 6 volume) (hu : MemLp u 6 volume) (hP : IsWeakFractionalPower α v P)
    (hQ : IsWeakFractionalPower α u Q) :
    IsWeakFractionalPower α (fun y => v y + u y) (fun y => P y + Q y) := by
  have h := FreeExistsInternal.sub_power h1 h2 (u := fun y => -u y) hv hu.neg hP
    (LinearSolveCore.weakPower_neg hQ)
  simpa only [sub_neg_eq_add] using h

theorem power_sum {ι : Type*} {α : ℝ} (h1 : 1 < α) (h2 : α < 3 / 2) (s : Finset ι) (c : ι → ℝ)
    (f : ι → Space → Space) (h : ∀ i ∈ s, MemLp (f i) 6 volume ∧ ∃ P, IsWeakFractionalPower α (f i) P) :
    MemLp (fun y => ∑ i ∈ s, c i • f i y) 6 volume ∧
      ∃ P, IsWeakFractionalPower α (fun y => ∑ i ∈ s, c i • f i y) P := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨MemLp.zero', _, power_zero α⟩
  | insert a s ha ih =>
    obtain ⟨hm, Ps, hPs⟩ := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    obtain ⟨hfa, Pa, hPa⟩ := h a (Finset.mem_insert_self a s)
    simp only [Finset.sum_insert ha]
    have hsm : MemLp (fun y => c a • f a y) 6 volume := hfa.const_smul (c a)
    exact ⟨hsm.add hm, _, power_add h1 h2 hsm hm (LinearSolveCore.weakPower_smul (c a) hPa) hPs⟩

theorem fieldOf_power_exists {P : ChartParams} {D : FieldData} (hP : IsChartParams P)
    (hD : IsFieldData P 1 D) (β : ℝ) :
    ∃ Q : Space → Space, IsWeakFractionalPower (1 + P.eps) (fieldOf P D β) Q := by
  obtain ⟨H, hH, hH2, hmod⟩ := fieldOf_second_modulus hP hD β
  exact weakPower_of_secondModulus (by linarith [hP.eps_pos]) (by linarith [hP.eps_lt])
    (Breakdown.FracInternal.fieldOf_contDiff hP hD β) (fieldOf_memLp_six hP hD β) hH hH2 hmod

end ProfilePower

end FracInternal

namespace CellCert

namespace GivenFields

open SteadyCert

theorem profile_power_of {k N : ℕ} (α : ℝ) (D : ProfileData k) (d : FracCertData k N)
    (hD : IsProfileData D) (hd : IsProfileInstance D d) (hα : α = D.power) :
    ∀ p ∈ box d.radius, IsWeakFractionalPower α (d.profile p) (d.profilePower p) := by
  intro p _
  subst hα
  rw [hd.power_eq, hd.profile_eq]
  have hC := hD.chart
  have h1 : 1 < D.power := by rw [hD.power_eq]; linarith [hC.eps_pos]
  have h2 : D.power < 3 / 2 := by rw [hD.power_eq]; linarith [hC.eps_lt]
  have hex : ∃ P, IsWeakFractionalPower D.power (D.profile p) P :=
    (FracInternal.ProfilePower.power_sum h1 h2 D.index (fun μ => ProfileData.monomialOf p μ)
      (fun μ => fieldOf D.chart (D.part μ) (D.phase p)) (fun μ hμ =>
        ⟨FracInternal.ProfilePower.fieldOf_memLp_six hC (hD.parts μ hμ) _, by
          rw [hD.power_eq]; exact FracInternal.ProfilePower.fieldOf_power_exists hC (hD.parts μ hμ) _⟩)).2
  unfold ProfileData.powerField
  rw [dite_eq_left hex]
  exact hex.choose_spec

end GivenFields

end CellCert

end Breakdown
