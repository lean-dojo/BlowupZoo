/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertTorus.RegularStatements
import PDE.Analysis.Complex.Definitions

/-!
# A mild solution restarted at a later time is a mild solution

The Duhamel formula can be restarted at a later time: if `u` is a mild solution in `X` on `[a, b]`
and `a ≤ a' ≤ b`, then `u` is a mild solution on `[a', b]`, with the datum `u a'`. This is
`Breakdown.FarField.mildRestrict_holds`, the proposition `MildRestrict`. The proof splits the
Duhamel integral at `a'` and uses that the heat flow is a semigroup.
`Breakdown.FarField.smoothFieldOfOrbit_holds` of `NavierStokes.Unforced.CertTorus.SmoothFieldClosed`
uses it, as a hypothesis of `MildSmoothingOfLocalGain` and `OrbitSmoothOfWindows`.

## Motivation

The regularity argument applies a local statement repeatedly, each time with a new initial
time. For this a mild solution on `[a, b]` must again be a mild solution on `[a', b]` for
`a ≤ a' ≤ b`, with the datum `u(a')`. This is the proposition `MildRestrict`. It serves the
regularity of an orbit in the proof that a weak profile gives a profile, on the way from a
cell system to the statement on the torus (question `unforced`).

## The idea

Write the Duhamel formula at the time `t` and split the integral at `a'`. Apply `heatX (t - a')`
to the Duhamel formula at the time `a'`. The heat flow is a semigroup, it commutes with the
integral, and `heatX (t - a') (bilinX (a' - s) u v) = bilinX (t - s) u v`. So the heat flow
of `u(a')` is the heat flow of `u(a)` plus the part of the integral over `(a, a')`, and the
formula at `t` becomes the Duhamel formula with the initial time `a'`.

## Main results

* **all** `Breakdown.FarField.mildRestrict_holds`: the proposition `MildRestrict`. If
  `IsMildX u a b` and `a ≤ a' ≤ b`, then `IsMildX u a' b`.

The module has no other declaration.

## Relations

`Breakdown.FarField.MildRestrict` is defined in
`NavierStokes.Unforced.CertTorus.RegularStatements`, and `Breakdown.Freq.IsMildX` in
`NavierStokes.Unforced.FreqTr.Statements`. The proof uses `Breakdown.Freq.bilinShift_holds`
and `Breakdown.Freq.heat_holds` of `NavierStokes.Unforced.FreqTr.Realization`. The theorem is
used in `NavierStokes.Unforced.CertTorus.SmoothFieldClosed`, as a hypothesis of
`Breakdown.FarField.MildSmoothingOfLocalGain` and `Breakdown.FarField.OrbitSmoothOfWindows`.

## What stays open

Nothing: the statement is proved for every mild solution in `X`.
-/

@[expose] public section

open MeasureTheory Set Real

noncomputable section

namespace Breakdown.FarField

open Freq

/-- A mild solution in `X` on `[a, b]` is a mild solution on `[a', b]` for `a ≤ a' ≤ b`: if
`IsMildX u a b`, then `IsMildX u a' b`. This is the proposition `MildRestrict`. -/
theorem mildRestrict_holds : MildRestrict := by
  intro u a a' b hu haa' ha'b
  obtain ⟨hc, hm⟩ := hu
  refine ⟨hc.mono (Icc_subset_Icc_left haa'), fun t ht => ?_⟩
  have hat : t ∈ Icc a b := ⟨haa'.trans ht.1, ht.2⟩
  obtain ⟨hit, het⟩ := hm t hat
  obtain ⟨hia', hea'⟩ := hm a' ⟨haa', ha'b⟩
  have hA : IntervalIntegrable (fun s => bilinX (t - s) (u s) (u s)) volume a a' :=
    hit.mono_set (by
      rw [uIcc_of_le haa', uIcc_of_le hat.1]
      exact Icc_subset_Icc_right ht.1)
  have hB : IntervalIntegrable (fun s => bilinX (t - s) (u s) (u s)) volume a' t :=
    hit.mono_set (by
      rw [uIcc_of_le ht.1, uIcc_of_le hat.1]
      exact Icc_subset_Icc_left haa')
  refine ⟨hB, ?_⟩
  have hcongr : ∫ s in a..a', heatX (t - a') (bilinX (a' - s) (u s) (u s)) =
      ∫ s in a..a', bilinX (t - s) (u s) (u s) := by
    refine intervalIntegral.integral_congr_Ioo_of_le haa' fun s hs => ?_
    beta_reduce
    have h := bilinShift_holds (t - a') (a' - s) (sub_nonneg.2 ht.1) (sub_pos.2 hs.2) (u s) (u s)
    rw [sub_add_sub_cancel] at h
    exact h
  have hheat : heatX (t - a') (heatX (a' - a) (u a)) = heatX (t - a) (u a) := by
    have h := heat_holds.2.1 (t - a') (a' - a) (sub_nonneg.2 ht.1) (sub_nonneg.2 haa')
    rw [sub_add_sub_cancel] at h
    rw [h]
    rfl
  have hcomm : heatX (t - a') (∫ s in a..a', bilinX (a' - s) (u s) (u s)) =
      ∫ s in a..a', heatX (t - a') (bilinX (a' - s) (u s) (u s)) :=
    ((heatX (t - a')).intervalIntegral_comp_comm hia').symm
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hA hB
  have h3 : heatX (t - a') (u a') =
      heatX (t - a') (heatX (a' - a) (u a)) + ∫ s in a..a', bilinX (t - s) (u s) (u s) :=
    (congrArg (heatX (t - a')) hea').trans
      ((map_add (heatX (t - a')) _ _).trans (congrArg _ (hcomm.trans hcongr)))
  exact het.trans ((congrArg₂ (· + ·) hheat.symm hsplit.symm).trans ((add_assoc _ _ _).symm.trans
    (congrArg (fun z => z + ∫ s in a'..t, bilinX (t - s) (u s) (u s)) h3.symm)))

end Breakdown.FarField
