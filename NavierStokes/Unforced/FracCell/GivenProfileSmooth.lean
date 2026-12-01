/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.GivenProfileDefs
public import NavierStokes.Unforced.FracCell.GivenToolkit
public import NavierStokes.Unforced.FracCell.GivenProfileSmoothField

/-!
# The given profile is `C¹`, has a weak second derivative, is divergence free and symmetric

## Motivation

Four clauses of the steady fractional certificate describe the approximate profile of each
parameter qualitatively: it is `C¹`, its gradient has a weak second derivative, it is
divergence free at every point, and it has the symmetries of the class. This module proves
them for the profile given by chart data. It serves the analogue with fractional dissipation
(question `unforced`), in the step from the cell system to the cell certificate.

## The idea

The profile of the parameter `p` is the finite combination `Σ_μ p^μ F_μ` of chart fields at
the phase of `p`. Each chart field is `C¹`, has a gradient that is Lipschitz on every closed
ball, is divergence free, and commutes almost everywhere with the rotation by `2π / m` and
with the mirror (`NavierStokes.Unforced.FracCell.GivenProfileSmoothField`). These four
properties pass to finite combinations. A gradient that is Lipschitz on balls has its
derivative as a weak derivative, which gives the weak second derivative
`D.second p = fderiv ℝ (fderiv ℝ (D.profile p))`.

## Main results

All statements assume valid profile data `D` and `IsProfileInstance D d`, and hold for every
`p ∈ box d.radius`.

* **all** `Breakdown.CellCert.GivenFields.profile_smooth_of`: `d.profile p` is `C¹`.
* **all** `Breakdown.CellCert.GivenFields.profile_second_of`: `d.profileSecond p` is a weak
  second derivative of `d.gradProfile p` and is almost everywhere strongly measurable.
* **all** `Breakdown.CellCert.GivenFields.profile_divergence_of`: the divergence of
  `d.profile p` is zero at every point.
* **all** `Breakdown.CellCert.GivenFields.profile_class_of`: `d.profile p` is a class field
  of order `d.order`.

The module has 3 private lemmas.

## Relations

The module uses `Breakdown.FracInternal.fieldOf_contDiff`,
`Breakdown.FracInternal.fieldOf_fderiv_slopeOn`, `Breakdown.FracInternal.fieldOf_divergence`,
`Breakdown.FracInternal.fieldOf_turn` and `Breakdown.FracInternal.fieldOf_mirror` of
`NavierStokes.Unforced.FracCell.GivenProfileSmoothField`, and the lemmas on finite
combinations of `NavierStokes.Unforced.FracCell.GivenToolkit`.
`NavierStokes.Unforced.FracCell.FinalChain` uses the four theorems to close
`Breakdown.CellCert.FinalCellSystem.ProfileSmoothOfStatement` and the three statements after
it, and `NavierStokes.Unforced.FracCell.GivenProfileCentre` uses them at `p = 0`.

## What stays open

Nothing inside the module. Validity of the profile data and the instance relation are
hypotheses, which the cell system condition states.
-/

@[expose] public section

open scoped ContDiff
open MeasureTheory

noncomputable section

namespace Breakdown

namespace CellCert

namespace GivenFields

open SteadyCert

private theorem profile_fun_eq {k : ℕ} (D : ProfileData k) (p : Fin k → ℝ) :
    D.profile p = fun y => ∑ μ ∈ D.index, ProfileData.monomialOf p μ • fieldOf D.chart (D.part μ) (D.phase p) y :=
  rfl

private theorem profile_contDiff {k : ℕ} (D : ProfileData k) (hD : IsProfileData D) (p : Fin k → ℝ) :
    ContDiff ℝ 1 (D.profile p) := by
  rw [profile_fun_eq]
  exact ContDiff.sum fun μ hμ =>
    (FracInternal.fieldOf_contDiff hD.chart (hD.parts μ hμ) (D.phase p)).const_smul (ProfileData.monomialOf p μ)

private theorem parts_differentiable {k : ℕ} (D : ProfileData k) (hD : IsProfileData D) (p : Fin k → ℝ) :
    ∀ μ ∈ D.index, Differentiable ℝ (fieldOf D.chart (D.part μ) (D.phase p)) := fun μ hμ =>
  (FracInternal.fieldOf_contDiff hD.chart (hD.parts μ hμ) _).differentiable (by norm_num)

theorem profile_smooth_of {k N : ℕ} (D : ProfileData k) (d : FracCertData k N)
    (hD : IsProfileData D) (hd : IsProfileInstance D d) :
    ∀ p ∈ box d.radius, ContDiff ℝ 1 (d.profile p) := by
  intro p _
  rw [hd.profile_eq]
  exact profile_contDiff D hD p

theorem profile_second_of {k N : ℕ} (D : ProfileData k) (d : FracCertData k N)
    (hD : IsProfileData D) (hd : IsProfileInstance D d) :
    ∀ p ∈ box d.radius, IsWeakSecondDerivOf (d.gradProfile p) (d.profileSecond p) ∧
      AEStronglyMeasurable (d.profileSecond p) volume := by
  intro p _
  have hG : d.gradProfile p = fderiv ℝ (D.profile p) := by
    funext y
    simp only [FracCertData.gradProfile, hd.profile_eq]
  have hH : d.profileSecond p = fderiv ℝ (fderiv ℝ (D.profile p)) := by
    rw [hd.second_eq]
    rfl
  rw [hG, hH]
  apply FracInternal.weakSecond_of_slopeOn
  rw [profile_fun_eq, FracInternal.fderiv_finset_sum_smul _ _ _ (parts_differentiable D hD p)]
  exact FracInternal.slopeOn_finset_sum _ _ _ fun μ hμ =>
    FracInternal.fieldOf_fderiv_slopeOn hD.chart (hD.parts μ hμ) _

theorem profile_divergence_of {k N : ℕ} (D : ProfileData k) (d : FracCertData k N)
    (hD : IsProfileData D) (hd : IsProfileInstance D d) :
    ∀ p ∈ box d.radius, ∀ y, divergenceAt (d.profile p) y = 0 := by
  intro p _ y
  rw [hd.profile_eq, profile_fun_eq, FracInternal.divergenceAt_finset_sum _ _ _ (parts_differentiable D hD p)]
  exact Finset.sum_eq_zero fun μ hμ => by
    rw [FracInternal.fieldOf_divergence hD.chart (hD.parts μ hμ) _ y, mul_zero]

theorem profile_class_of {k N : ℕ} (D : ProfileData k) (d : FracCertData k N)
    (hD : IsProfileData D) (hd : IsProfileInstance D d) :
    ∀ p ∈ box d.radius, IsClassField d.order (d.profile p) := by
  intro p _
  rw [hd.profile_eq, hd.order_eq, profile_fun_eq]
  exact FracInternal.classField_finset_sum _ _ _ _ fun μ hμ =>
    ⟨FracInternal.fieldOf_turn hD.chart (hD.parts μ hμ) _, FracInternal.fieldOf_mirror hD.chart (hD.parts μ hμ) _⟩

end GivenFields

end CellCert

end Breakdown
