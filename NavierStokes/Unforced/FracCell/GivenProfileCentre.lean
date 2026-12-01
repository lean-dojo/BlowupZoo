/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.GivenProfileSmooth
public import NavierStokes.Unforced.FracCell.GivenProfileBounds

/-!
# The centre field of the cell certificate is the given profile at parameter zero

## Motivation

The cell certificate has a centre field, a fixed profile around which the model of the cell
system is built, and asks that it is `C¹` with a weak second derivative, divergence free,
symmetric, and decays. In the cell system the centre is the given profile at the parameter
`p = 0`. This module transfers the clauses on the profile to the centre. It serves the
analogue with fractional dissipation (question `unforced`), in the step from the cell system
to the cell certificate.

## The idea

The clauses on the profile are proved for certificate data whose profile fields are those
of the profile data `D` (`IsProfileInstance`). The auxiliary data `instanceOf D c` take the
cell data `c` and replace the order, the radii, the rotation rate, the multiplier, the
profile, its second derivative and its fractional power by the ones of `D`; they satisfy
`IsProfileInstance` by definition, and `0` is in their box. The centre of `c` is
`D.profile 0` by hypothesis (`IsCentreInstance`), so each clause on the centre is the
corresponding clause on the profile at `p = 0`. The second derivative `D.second 0` is the
derivative of the gradient; it is symmetric where it exists, by the symmetry of second
derivatives, and it is zero elsewhere by the convention of Lean.

## Main results

All statements assume valid profile data `D` and `IsCentreInstance D c`.

* **all** `Breakdown.CellCert.GivenFields.centre_smooth_of`: `c.centre` is `C¹`.
* **all** `Breakdown.CellCert.GivenFields.centre_second_of`: `c.centreSecond` is a weak second
  derivative of `c.centreGrad` and is almost everywhere strongly measurable.
* **all** `Breakdown.CellCert.GivenFields.centre_divergence_of`: the divergence of `c.centre`
  is zero at every point.
* **all** `Breakdown.CellCert.GivenFields.centre_class_of`: `c.centre` is a class field of
  order `c.order`.
* **all** `Breakdown.CellCert.GivenFields.centre_bounds_of`: there is `C` with
  `‖c.centre y‖ ≤ C (1 + ‖y‖)⁻¹`, `‖c.centreGrad y‖ ≤ C (1 + ‖y‖)⁻²` and
  `‖c.centreSecond y‖ ≤ C (1 + ‖y‖)⁻³` for all `y`.
* **all** `Breakdown.CellCert.GivenFields.centreSecond_symm_of`:
  `c.centreSecond y u w = c.centreSecond y w u` for all `y`, `u`, `w`.
* **construction** `Breakdown.CellCert.GivenFields.GivenProfileCentreInternal.instanceOf`: the
  certificate data described above.

There are 3 further lemmas on `instanceOf` and on the symmetry of second derivatives.

## Relations

The module uses the clauses on the profile of
`NavierStokes.Unforced.FracCell.GivenProfileSmooth` and
`Breakdown.FracCellInternal.profile_bounds_everywhere` of
`NavierStokes.Unforced.FracCell.GivenProfileBounds`. `NavierStokes.Unforced.FracCell.FinalChain`
uses the six theorems to close `Breakdown.CellCert.FinalCellSystem.CentreSmoothOfStatement`
and the five statements next to it in `NavierStokes.Unforced.FracCell.CellSystemFinalDefs`.
`NavierStokes.Unforced.FracCell.GivenProfileCentreTrace` and
`NavierStokes.Unforced.FracCell.SystemBridgeSumWeights` use them as well.

## What stays open

Nothing inside the module. The equalities `c.centre = D.profile 0`,
`c.centreSecond = D.second 0` and `c.order = D.chart.m` are hypotheses, which the cell system
condition states.
-/

@[expose] public section

open scoped ContDiff
open MeasureTheory

noncomputable section

namespace Breakdown

namespace CellCert

namespace GivenFields

open SteadyCert

namespace GivenProfileCentreInternal

def instanceOf {k N : ℕ} (D : ProfileData k) (c : FracCellData k N) : FracCertData k N :=
  { c.toFracCertData with
    order := D.chart.m
    radius := D.radius
    rotationRate := D.rate
    multiplier := D.multiplier
    profile := D.profile
    profileSecond := D.second
    profilePower := D.powerField }

theorem instanceOf_isInstance {k N : ℕ} (D : ProfileData k) (c : FracCellData k N) :
    IsProfileInstance D (instanceOf D c) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem zero_mem_box {k N : ℕ} (D : ProfileData k) (c : FracCellData k N) (hD : IsProfileData D) :
    (0 : Fin k → ℝ) ∈ box (instanceOf D c).radius := fun i => by
  simpa [instanceOf] using hD.radius_nonneg i

theorem second_symm_of_differentiable {f : Space → Space} (hf : Differentiable ℝ f) (y u w : Space) :
    fderiv ℝ (fderiv ℝ f) y u w = fderiv ℝ (fderiv ℝ f) y w u := by
  by_cases h : DifferentiableAt ℝ (fderiv ℝ f) y
  · exact second_derivative_symmetric_of_eventually
      (Filter.Eventually.of_forall fun z => (hf z).hasFDerivAt) h.hasFDerivAt u w
  · simp [fderiv_zero_of_not_differentiableAt h]

end GivenProfileCentreInternal

open GivenProfileCentreInternal

theorem centre_smooth_of {k N : ℕ} (D : ProfileData k) (c : FracCellData k N)
    (hD : IsProfileData D) (hc : IsCentreInstance D c) : ContDiff ℝ 1 c.centre := by
  rw [hc.centre_eq]
  exact profile_smooth_of D (instanceOf D c) hD (instanceOf_isInstance D c) 0 (zero_mem_box D c hD)

theorem centre_second_of {k N : ℕ} (D : ProfileData k) (c : FracCellData k N)
    (hD : IsProfileData D) (hc : IsCentreInstance D c) :
    IsWeakSecondDerivOf c.centreGrad c.centreSecond ∧ AEStronglyMeasurable c.centreSecond volume := by
  have h := profile_second_of D (instanceOf D c) hD (instanceOf_isInstance D c) 0 (zero_mem_box D c hD)
  have hg : c.centreGrad = (instanceOf D c).gradProfile 0 := by
    funext y
    simp only [FracCellData.centreGrad, FracCertData.gradProfile, hc.centre_eq]
    rfl
  rw [hg, hc.centreSecond_eq]
  exact h

theorem centre_divergence_of {k N : ℕ} (D : ProfileData k) (c : FracCellData k N)
    (hD : IsProfileData D) (hc : IsCentreInstance D c) : ∀ y, divergenceAt c.centre y = 0 := by
  rw [hc.centre_eq]
  exact profile_divergence_of D (instanceOf D c) hD (instanceOf_isInstance D c) 0 (zero_mem_box D c hD)

theorem centre_class_of {k N : ℕ} (D : ProfileData k) (c : FracCellData k N)
    (hD : IsProfileData D) (hc : IsCentreInstance D c) : IsClassField c.order c.centre := by
  rw [hc.centre_eq, hc.order_eq]
  exact profile_class_of D (instanceOf D c) hD (instanceOf_isInstance D c) 0 (zero_mem_box D c hD)

theorem centre_bounds_of {k N : ℕ} (D : ProfileData k) (c : FracCellData k N)
    (hD : IsProfileData D) (hc : IsCentreInstance D c) :
    ∃ C : ℝ, ∀ y, ‖c.centre y‖ ≤ C * (1 + ‖y‖) ^ (-(1 : ℝ)) ∧
      ‖c.centreGrad y‖ ≤ C * (1 + ‖y‖) ^ (-(2 : ℝ)) ∧ ‖c.centreSecond y‖ ≤ C * (1 + ‖y‖) ^ (-(3 : ℝ)) := by
  obtain ⟨C, hC⟩ := FracCellInternal.profile_bounds_everywhere D hD D.radius
  refine ⟨C, fun y => ?_⟩
  have h0 : (0 : Fin k → ℝ) ∈ box D.radius := zero_mem_box D c hD
  simp only [FracCellData.centreGrad, hc.centre_eq, hc.centreSecond_eq]
  exact hC 0 h0 y

theorem centreSecond_symm_of {k N : ℕ} (D : ProfileData k) (c : FracCellData k N)
    (hD : IsProfileData D) (hc : IsCentreInstance D c) :
    ∀ y (u w : Space), c.centreSecond y u w = c.centreSecond y w u := by
  intro y u w
  have hs := centre_smooth_of D c hD hc
  rw [hc.centre_eq] at hs
  rw [hc.centreSecond_eq]
  exact second_symm_of_differentiable (hs.differentiable one_ne_zero) y u w

end GivenFields

end CellCert

end Breakdown
