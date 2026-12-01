/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCert.StDecay
public import PDE.Analysis.Complex.Definitions

/-!
# A weak rotating profile gives a rotating profile: the assembly

## Motivation

The second half of the fractional certificate theorem says that the weak rotating profile
found by the fixed point gives a rotating profile in the sense of the fractional breakdown
statements: smooth, with a pressure, nonzero, with decay of all derivatives. This module puts
the parts of the proof together. It serves the step "a weak rotating profile is a profile" of
the analogue with fractional dissipation (question `unforced`).

## The idea

Let `U` be a weak rotating profile with rate `a`. It has all moments. So its field is smooth
and divergence free and solves the profile equation with a smooth pressure and viscosity one.
The decay of the derivatives of the field follows by strong induction on the order, from the
base bound and the step. With this decay, the fractional power of the field is smooth and
decays, and so does the pressure gradient. The field is not identically zero because `U` is
not zero. The witness of the profile is the field of `U` itself, with the rate `a` and the
viscosity one.

## Main results

* **all** `Breakdown.FracCert.weakToProfile_of`: assume `ProfileMomentsStatement`,
  `WeakProfileRegularStatement`, `ProfileDecayBaseStatement`, `ProfileDecayStepStatement`,
  `PowerDecayStatement`, `PressureDecayStatement` and `ProfileNonzeroStatement`. Then for
  `1 < α < 5/4`, if a weak rotating profile exists, `RotatingFractionalProfileExists α` holds
  (`WeakToProfileStatement`).

There is one private lemma, the induction for the decay.

## Relations

The propositions are defined in `NavierStokes.Unforced.FracCert.StDecay`,
`NavierStokes.Unforced.FracCert.StWeakRegular`, `NavierStokes.Unforced.FracCert.StMildProfile`
and `NavierStokes.Unforced.FracCert.StWeak`; the conclusion is
`Breakdown.RotatingFractionalProfileExists` of `NavierStokes.Unforced.Frac.Defs`.
`NavierStokes.Unforced.FracCert.Main` supplies the seven hypotheses and uses the result in
`Breakdown.SteadyCert.fracCertificate_profile_proved`.

## What stays open

The seven hypotheses are propositions that other modules of the folder prove. The statement
is an implication between two existence statements; it does not record that the profile is
the field of the weak profile, which the proof shows.
-/

@[expose] public section

open MeasureTheory Set Real
open scoped ENNReal ContDiff

noncomputable section

namespace Breakdown.FracCert

open Breakdown.Freq Breakdown.SmoothFlow

private theorem profileDecay_of_parts (hB : ProfileDecayBaseStatement)
    (hS : ProfileDecayStepStatement) {α a : ℝ} (h1 : 1 < α) (h2 : α < 5 / 4) {U : X}
    (hU : IsWeakRotatingProfile α a U) (hm : HasAllMoments U) : ProfileDecay α U := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rcases Nat.eq_zero_or_pos j with rfl | _
    · obtain ⟨C, hC⟩ := hB α h1 h2 a U hU hm
      refine ⟨C, fun y => ?_⟩
      rw [norm_iteratedFDeriv_zero]
      simpa using hC y
    · exact hS α h1 h2 a U hU hm j ih

theorem weakToProfile_of (hM : ProfileMomentsStatement) (hR : WeakProfileRegularStatement)
    (hB : ProfileDecayBaseStatement) (hS : ProfileDecayStepStatement)
    (hPw : PowerDecayStatement) (hPr : PressureDecayStatement) (hN : ProfileNonzeroStatement) :
    WeakToProfileStatement := by
  intro α h1 h2 hW
  obtain ⟨a, U, hU⟩ := hW
  have hm := hM α h1 h2 a U hU
  obtain ⟨hV, hdiv, P, hP, hres⟩ := hR α h1 h2 a U hU hm
  have hD := profileDecay_of_parts hB hS h1 h2 hU hm
  obtain ⟨hPws, hPwd⟩ := hPw α h1 h2 a U hU hm hD
  have hPrd := hPr α h1 h2 a U hU hm hD P hP hres
  obtain ⟨y₀, hy₀⟩ := hN U hU.1 hm
  refine ⟨profileField U, P, a, 1, one_pos, hV, hP, hPws, hres, hdiv, ⟨y₀, hy₀⟩, fun j => ?_⟩
  obtain ⟨C₁, hC₁⟩ := hD j
  obtain ⟨C₂, hC₂⟩ := hPrd j
  obtain ⟨C₃, hC₃⟩ := hPwd j
  refine ⟨max C₁ (max C₂ C₃), fun y => ⟨?_, ?_, ?_⟩⟩
  · exact (hC₁ y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg (by positivity) _))
  · exact (hC₂ y).trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_right _ _)) (Real.rpow_nonneg (by positivity) _))
  · exact (hC₃ y).trans (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_right _ _)) (Real.rpow_nonneg (by positivity) _))

end Breakdown.FracCert
