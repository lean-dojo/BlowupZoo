/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Cert.CoercivePieceDensityPassageRight
public import NavierStokes.Unforced.Cert.ExtendedCoercivePieceDensityMeasure
public import NavierStokes.Unforced.Cert.CoerciveDensityPassagePairing

/-!
# The right side of the linearized equation along a smooth approximation

For a general perturbation the right side `F` of the linearized equation is given only weakly, and
the explicit field `rightSideLimit = g - tr H + G(W) + (∇W)(v) + Σ κᵢ bᵢ` is its candidate. The main
result is `Breakdown.CoerciveWeak.Internal.PassageRight.pairing_rightSideLimit_eq_one`: if
`SolenoidalModeHolds` holds and `M` is orthogonal to gradients, then `⟨F, M⟩ = ⟨rightSideLimit, M⟩`.
`NavierStokes.Unforced.Cert.ExtendedCoercivePieceDensityPassage` uses it together with
`Breakdown.CoerciveWeak.Internal.PassageRight.smoothRight_tendsto_one`, the convergence of the right
sides of a smooth approximation in `L²` over a period.

## Motivation

In the density inequality the right side `F` of the linearized equation is paired with the
multiplier field. For a general perturbation `F` is given only weakly, by `IsRightSide`. To
pass to the limit along smooth perturbations `uₙ`, the right sides of the `uₙ` must converge,
and the pairing must not depend on the representative of `F`. This module proves both for a
model profile that is once continuously differentiable. It serves the passage to the limit in
the coercive estimate of an extended certificate (question `unforced`).

## The idea

For a perturbation with the fields `(v, G, H, g)` the candidate is the explicit field
`rightSideLimit = g - tr H + G(W) + (∇W)(v) + Σ κᵢ bᵢ`, where the `bᵢ` are the actuators. It
is square integrable over a period, because `|W| ≤ D`, `|∇W| ≤ D/(1 + |y|)²` and
`v/(1 + |y|)` is square integrable. For a smooth perturbation `u` the field `L u + Σ κᵢ bᵢ` is
this expression, and the four convergences in the definition of a smooth approximation give
convergence in `L²` over a period. A right side `F` in the weak sense differs from
`rightSideLimit` by a field that is orthogonal to all divergence-free test fields, in
space-time and then over a period. A multiplier field `M` is orthogonal to gradients, so by
the solenoidal projection `⟨F, M⟩ = ⟨rightSideLimit, M⟩`.

## Main results

* **all** `Breakdown.CoerciveWeak.Internal.PassageRight.smoothRight_tendsto_one`: for a
  perturbation `(v, G, H, g)`, a smooth approximation `uₙ` of it and a model with
  `‖∇ʲW‖ ≤ D/(1 + |y|)^(j+1)` for `j ≤ 1`, the fields `L uₙ + Σ κᵢ bᵢ` converge to
  `rightSideLimit` in `L²` over a period. It assumes `SmoothPerturbationIsPerturbationHolds`.
* **all** `Breakdown.CoerciveWeak.Internal.PassageRight.pairing_rightSideLimit_eq_one`: if `F`
  is a periodic square integrable right side in the sense of `IsRightSide` and `M` is
  periodic, square integrable and orthogonal to the gradients of periodic test potentials,
  then `⟨F, M⟩ = ⟨rightSideLimit, M⟩`. It assumes `SolenoidalModeHolds`.
* **all** `Breakdown.CoerciveWeak.Internal.PassageRight.rightSideLimit_memL2_one`: the field
  `rightSideLimit` is measurable and square integrable over a period, when the actuators are
  and `v/(1 + |y|)` is.
* **all** `Breakdown.CoerciveWeak.Internal.PassageRight.smoothRight_memL2_one`: the same for
  `L u + Σ κᵢ bᵢ` with a smooth perturbation `u`.
* **all** `Breakdown.CoerciveWeak.Internal.PassageRight.rightSide_spaceTime_one` and
  `Breakdown.CoerciveWeak.Internal.PassageRight.rightSide_orthogonal_periodic_one`: the
  difference `F - rightSideLimit` has integral zero against every divergence-free test field
  in space-time, and against every periodic test field over a period.

And 2 further lemmas: pointwise bounds for `W` and `∇W` from the decay.

## Relations

The module uses the lemmas for a model with two derivatives in
`NavierStokes.Unforced.Cert.CoercivePieceDensityPassageRight` and
`NavierStokes.Unforced.Cert.CoerciveDensityPassagePairing`, and the continuity of the gradient
from `NavierStokes.Unforced.Cert.ExtendedCoercivePieceDensityMeasure`. The definition
`Breakdown.IsRightSide` is in `NavierStokes.Unforced.Cert.Statement`. The results are used by
`NavierStokes.Unforced.Cert.ExtendedCoercivePieceDensityPassage` for the convergence of the
pairing and of the multiplier gap.

## What stays open

The statements are for a given perturbation and a given smooth approximation; that every
perturbation has one is a separate proposition. The decay of the model is a hypothesis.
-/

@[expose] public section

open scoped ContDiff ENNReal Topology
open MeasureTheory Filter

noncomputable section

namespace Breakdown

namespace CoerciveWeak

namespace Internal.PassageRight

open Coercive Coercive.Internal Coercive.Internal.PassageLimit

/-- For a perturbation `(v, G, H, g)` and a model `W`, the field `rightSideLimit W act κ v G H g` is
measurable and square integrable over a period. It assumes that the actuators `act i` are measurable
and square integrable over a period and that `v/(1 + |y|)` is square integrable over a period. The
model `W` is `C¹` in `(σ, y)` with `‖∇ʲW‖ ≤ D/(1 + |y|)^(j+1)` for `j ≤ 1`. -/
theorem rightSideLimit_memL2_one {k : ℕ} {Γ : Set Symmetry} {P : ℝ} {W : ℝ → Space → Space}
    {act : Fin k → ℝ → Space → Space} (κ : Fin k → ℝ) {v : ℝ → Space → Space}
    {G : ℝ → Space → (Space →L[ℝ] Space)} {H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)}
    {g : ℝ → Space → Space} (hv : IsPerturbation Γ P v G H g)
    (hW : ContDiff ℝ 1 (fun z : ℝ × Space => W z.1 z.2))
    (hWdecay : ∃ D, ∀ σ y, ∀ j ≤ 1, ‖iteratedFDeriv ℝ j (W σ) y‖ ≤ D / (1 + ‖y‖) ^ (j + 1))
    (hactm : ∀ i, AEStronglyMeasurable (fun z : ℝ × Space => act i z.1 z.2) volume)
    (hact2 : ∀ i, periodLIntegral (fun σ y => ‖act i σ y‖ ^ 2) < ⊤)
    (hvw : periodLIntegral (fun σ y => ‖v σ y‖ ^ 2 / (1 + ‖y‖) ^ 2) < ⊤) :
    AEStronglyMeasurable (fun z : ℝ × Space => rightSideLimit W act κ v G H g z.1 z.2) volume ∧
      periodLIntegral (fun σ y => ‖rightSideLimit W act κ v G H g σ y‖ ^ 2) < ⊤ := by
  obtain ⟨D, hD⟩ := hWdecay
  have hW0 : ∀ σ y, ‖W σ y‖ ≤ |D| := fun σ y => by
    have h0 := hD σ y 0 (by norm_num)
    rw [norm_iteratedFDeriv_zero, zero_add, pow_one] at h0
    have hr : (1 : ℝ) ≤ 1 + ‖y‖ := by linarith [norm_nonneg y]
    have : D / (1 + ‖y‖) ≤ |D| := by
      rcases le_or_gt 0 D with hD0 | hD0
      · exact (div_le_self hD0 hr).trans (le_abs_self D)
      · exact (div_neg_of_neg_of_pos hD0 (by linarith)).le.trans (abs_nonneg D)
    exact h0.trans this
  have hDW : ∀ σ y, ‖fderiv ℝ (W σ) y (v σ y)‖ ^ 2 ≤ D ^ 2 * (‖v σ y‖ ^ 2 / (1 + ‖y‖) ^ 2) := fun σ y => by
    have h1 := hD σ y 1 (by norm_num)
    rw [norm_iteratedFDeriv_one] at h1
    set a := ‖fderiv ℝ (W σ) y‖ with ha
    set r := 1 + ‖y‖ with hr
    have hr1 : 1 ≤ r := by rw [hr]; linarith [norm_nonneg y]
    have hr0 : 0 < r := by linarith
    have ha0 : 0 ≤ a := norm_nonneg _
    have har : a * r ^ 2 ≤ D := by
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < r ^ (1 + 1))).1 h1
      simpa using this
    have har' : a * r ≤ D :=
      (mul_le_mul_of_nonneg_left (by nlinarith : r ≤ r ^ 2) ha0).trans har
    have hD0 : 0 ≤ D := le_trans (by positivity) har'
    have happ : ‖fderiv ℝ (W σ) y (v σ y)‖ ≤ a * ‖v σ y‖ := ContinuousLinearMap.le_opNorm _ _
    have hsq : ‖fderiv ℝ (W σ) y (v σ y)‖ ^ 2 ≤ (a * r) ^ 2 * (‖v σ y‖ ^ 2 / r ^ 2) := by
      rw [show (a * r) ^ 2 * (‖v σ y‖ ^ 2 / r ^ 2) = (a * ‖v σ y‖) ^ 2 by field_simp]
      exact pow_le_pow_left₀ (norm_nonneg _) happ 2
    refine hsq.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    exact pow_le_pow_left₀ (mul_nonneg ha0 hr0.le) har' 2
  have mg := hv.measurable_derivative
  have mt : AEStronglyMeasurable (fun z : ℝ × Space => -secondDerivTrace (H z.1 z.2)) volume :=
    (continuous_secondDerivTrace.comp_aestronglyMeasurable hv.measurable_secondDeriv).neg
  have mGW : AEStronglyMeasurable (fun z : ℝ × Space => G z.1 z.2 (W z.1 z.2)) volume :=
    isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
      (hv.measurable_gradient.prodMk hW.continuous.aestronglyMeasurable)
  have mDW : AEStronglyMeasurable (fun z : ℝ × Space => fderiv ℝ (W z.1) z.2 (v z.1 z.2)) volume :=
    isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
      ((continuous_slice_fderiv hW).aestronglyMeasurable.prodMk hv.measurable_velocity)
  have hs := periodL2_sum (A := fun i σ y => κ i • act i σ y) Finset.univ
    (fun i => (hactm i).const_smul (κ i)) (fun i => periodL2_of_le (C := κ i ^ 2) (sq_nonneg _)
      (fun σ y => by rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]) (hact2 i))
  have l1 := periodL2_add (A := g) (B := fun σ y => -secondDerivTrace (H σ y)) mg mt hv.derivative_finite
    (by simpa only [norm_neg] using hv.sumSecondPartials_finite)
  have m1 : AEStronglyMeasurable (fun z : ℝ × Space => g z.1 z.2 + -secondDerivTrace (H z.1 z.2)) volume := mg.add mt
  have l2 := periodL2_add (A := fun σ y => g σ y + -secondDerivTrace (H σ y)) (B := fun σ y => G σ y (W σ y))
    m1 mGW l1 (periodL2_of_le (f := fun σ y => matSq (G σ y)) (C := 3 * |D| ^ 2) (by positivity)
      (fun σ y => by
        have e1 : ‖G σ y (W σ y)‖ ≤ ‖G σ y‖ * |D| :=
          (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left (hW0 σ y) (norm_nonneg _))
        have e2 := opNorm_sq_le_matSq (G σ y)
        calc ‖G σ y (W σ y)‖ ^ 2 ≤ (‖G σ y‖ * |D|) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) e1 2
          _ = ‖G σ y‖ ^ 2 * |D| ^ 2 := by ring
          _ ≤ (3 * matSq (G σ y)) * |D| ^ 2 := mul_le_mul_of_nonneg_right e2 (by positivity)
          _ = 3 * |D| ^ 2 * matSq (G σ y) := by ring) hv.gradient_finite)
  have m2 : AEStronglyMeasurable (fun z : ℝ × Space => g z.1 z.2 + -secondDerivTrace (H z.1 z.2)
      + G z.1 z.2 (W z.1 z.2)) volume := m1.add mGW
  have l3 := periodL2_add (A := fun σ y => g σ y + -secondDerivTrace (H σ y) + G σ y (W σ y))
    (B := fun σ y => fderiv ℝ (W σ) y (v σ y)) m2 mDW l2
    (periodL2_of_le (C := D ^ 2) (sq_nonneg _) hDW hvw)
  have m3 : AEStronglyMeasurable (fun z : ℝ × Space => g z.1 z.2 + -secondDerivTrace (H z.1 z.2)
      + G z.1 z.2 (W z.1 z.2) + fderiv ℝ (W z.1) z.2 (v z.1 z.2)) volume := m2.add mDW
  have l4 := periodL2_add (A := fun σ y => g σ y + -secondDerivTrace (H σ y) + G σ y (W σ y)
      + fderiv ℝ (W σ) y (v σ y)) (B := fun σ y => ∑ i, κ i • act i σ y) m3 hs.1 l3 hs.2
  have e : ∀ σ y, rightSideLimit W act κ v G H g σ y = g σ y + -secondDerivTrace (H σ y) + G σ y (W σ y)
      + fderiv ℝ (W σ) y (v σ y) + ∑ i, κ i • act i σ y := fun σ y => by
    simp only [rightSideLimit, sub_eq_add_neg]
  simp only [e]
  exact ⟨m3.add hs.1, l4⟩

/-- If `SmoothPerturbationIsPerturbationHolds` holds, `smoothRight P W u + Σ κᵢ act i` is measurable
and square integrable over a period. Here `u` is a smooth perturbation, the actuators `act i` are
measurable and square integrable over a period, and the model `W` is `C¹` in `(σ, y)` with
`‖∇ʲW‖ ≤ D/(1 + |y|)^(j+1)` for `j ≤ 1`. -/
theorem smoothRight_memL2_one {k : ℕ} {P : ℝ} {W : ℝ → Space → Space} {act : Fin k → ℝ → Space → Space}
    (κ : Fin k → ℝ) {u : ℝ → Space → Space} (hSP : SmoothPerturbationIsPerturbationHolds)
    (hu : IsSmoothPerturbation P u)
    (hW : ContDiff ℝ 1 (fun z : ℝ × Space => W z.1 z.2))
    (hWdecay : ∃ D, ∀ σ y, ∀ j ≤ 1, ‖iteratedFDeriv ℝ j (W σ) y‖ ≤ D / (1 + ‖y‖) ^ (j + 1))
    (hactm : ∀ i, AEStronglyMeasurable (fun z : ℝ × Space => act i z.1 z.2) volume)
    (hact2 : ∀ i, periodLIntegral (fun σ y => ‖act i σ y‖ ^ 2) < ⊤) :
    AEStronglyMeasurable (fun z : ℝ × Space => smoothRight P W u z.1 z.2 + ∑ i, κ i • act i z.1 z.2) volume ∧
      periodLIntegral (fun σ y => ‖smoothRight P W u σ y + ∑ i, κ i • act i σ y‖ ^ 2) < ⊤ := by
  have h := rightSideLimit_memL2_one κ (hSP P u hu) hW hWdecay hactm hact2 hu.weighted_finite
  simp only [smoothRight_add_eq]
  exact h

theorem norm_field_le_abs_one {W : ℝ → Space → Space} {D : ℝ}
    (hD : ∀ σ y, ∀ j ≤ 1, ‖iteratedFDeriv ℝ j (W σ) y‖ ≤ D / (1 + ‖y‖) ^ (j + 1)) (σ : ℝ) (y : Space) :
    ‖W σ y‖ ≤ |D| := by
  have h0 := hD σ y 0 (by norm_num)
  rw [norm_iteratedFDeriv_zero, zero_add, pow_one] at h0
  have hr : (1 : ℝ) ≤ 1 + ‖y‖ := by linarith [norm_nonneg y]
  have : D / (1 + ‖y‖) ≤ |D| := by
    rcases le_or_gt 0 D with hD0 | hD0
    · exact (div_le_self hD0 hr).trans (le_abs_self D)
    · exact (div_neg_of_neg_of_pos hD0 (by linarith)).le.trans (abs_nonneg D)
  exact h0.trans this

theorem norm_fderiv_field_apply_sq_le_one {W : ℝ → Space → Space} {D : ℝ}
    (hD : ∀ σ y, ∀ j ≤ 1, ‖iteratedFDeriv ℝ j (W σ) y‖ ≤ D / (1 + ‖y‖) ^ (j + 1)) (σ : ℝ) (y x : Space) :
    ‖fderiv ℝ (W σ) y x‖ ^ 2 ≤ D ^ 2 * (‖x‖ ^ 2 / (1 + ‖y‖) ^ 2) := by
  have h1 := hD σ y 1 (by norm_num)
  rw [norm_iteratedFDeriv_one] at h1
  set a := ‖fderiv ℝ (W σ) y‖ with ha
  set r := 1 + ‖y‖ with hr
  have hr1 : 1 ≤ r := by rw [hr]; linarith [norm_nonneg y]
  have hr0 : 0 < r := by linarith
  have ha0 : 0 ≤ a := norm_nonneg _
  have har : a * r ^ 2 ≤ D := by
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < r ^ (1 + 1))).1 h1
    simpa using this
  have har' : a * r ≤ D :=
    (mul_le_mul_of_nonneg_left (by nlinarith : r ≤ r ^ 2) ha0).trans har
  have happ : ‖fderiv ℝ (W σ) y x‖ ≤ a * ‖x‖ := ContinuousLinearMap.le_opNorm _ _
  have hsq : ‖fderiv ℝ (W σ) y x‖ ^ 2 ≤ (a * r) ^ 2 * (‖x‖ ^ 2 / r ^ 2) := by
    rw [show (a * r) ^ 2 * (‖x‖ ^ 2 / r ^ 2) = (a * ‖x‖) ^ 2 by field_simp]
    exact pow_le_pow_left₀ (norm_nonneg _) happ 2
  refine hsq.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  exact pow_le_pow_left₀ (mul_nonneg ha0 hr0.le) har' 2

/-- If `SmoothPerturbationIsPerturbationHolds` holds, `smoothRight P W uₙ + Σ κᵢ act i` converges to
`rightSideLimit W act κ v G H g` in `L²` over a period. Here `(v, G, H, g)` is a perturbation, `uₙ`
a smooth approximation of it, and the model satisfies `‖∇ʲW‖ ≤ D/(1 + |y|)^(j+1)` for `j ≤ 1`. -/
theorem smoothRight_tendsto_one {k : ℕ} {Γ : Set Symmetry} {P : ℝ} {W : ℝ → Space → Space}
    {act : Fin k → ℝ → Space → Space} (κ : Fin k → ℝ) {v : ℝ → Space → Space}
    {G : ℝ → Space → (Space →L[ℝ] Space)} {H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)}
    {g : ℝ → Space → Space} {u : ℕ → ℝ → Space → Space} (hSP : SmoothPerturbationIsPerturbationHolds)
    (hv : IsPerturbation Γ P v G H g) (hu : IsSmoothApproximation P v G H g u)
    (hWdecay : ∃ D, ∀ σ y, ∀ j ≤ 1, ‖iteratedFDeriv ℝ j (W σ) y‖ ≤ D / (1 + ‖y‖) ^ (j + 1)) :
    Tendsto (fun n => periodLIntegral (fun σ y => ‖smoothRight P W (u n) σ y + ∑ i, κ i • act i σ y
      - rightSideLimit W act κ v G H g σ y‖ ^ 2)) atTop (𝓝 0) := by
  obtain ⟨D, hD⟩ := hWdecay
  set C : ℝ := 4 * (3 + 3 * |D| ^ 2 + D ^ 2) with hC
  have hC0 : 0 ≤ C := by positivity
  set f : ℕ → ℝ → Space → ℝ := fun n σ y => ‖transportPart P (u n) σ y - g σ y‖ ^ 2
    + secondDerivSq (secondDerivField (u n) σ y - H σ y) + matSq (gradField (u n) σ y - G σ y)
    + ‖u n σ y - v σ y‖ ^ 2 / (1 + ‖y‖) ^ 2 with hf
  have hpt : ∀ n σ y, ‖smoothRight P W (u n) σ y + ∑ i, κ i • act i σ y
      - rightSideLimit W act κ v G H g σ y‖ ^ 2 ≤ C * f n σ y := fun n σ y => by
    rw [smoothRight_add_eq, rightSideLimit_sub]
    refine (norm_add_four_sq_le _ _ _ _).trans ?_
    have e2 : ‖-secondDerivTrace (secondDerivField (u n) σ y - H σ y)‖ ^ 2 ≤ 3 * secondDerivSq (secondDerivField (u n) σ y - H σ y) := by
      rw [norm_neg]; exact Coercive.secondTrace_sq_le _
    have e3 : ‖(gradField (u n) σ y - G σ y) (W σ y)‖ ^ 2 ≤ 3 * |D| ^ 2 * matSq (gradField (u n) σ y - G σ y) := by
      have e1 : ‖(gradField (u n) σ y - G σ y) (W σ y)‖ ≤ ‖gradField (u n) σ y - G σ y‖ * |D| :=
        (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left (norm_field_le_abs_one hD σ y)
          (norm_nonneg _))
      have e2 := opNorm_sq_le_matSq (gradField (u n) σ y - G σ y)
      calc ‖(gradField (u n) σ y - G σ y) (W σ y)‖ ^ 2 ≤ (‖gradField (u n) σ y - G σ y‖ * |D|) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) e1 2
        _ = ‖gradField (u n) σ y - G σ y‖ ^ 2 * |D| ^ 2 := by ring
        _ ≤ (3 * matSq (gradField (u n) σ y - G σ y)) * |D| ^ 2 := mul_le_mul_of_nonneg_right e2 (by positivity)
        _ = 3 * |D| ^ 2 * matSq (gradField (u n) σ y - G σ y) := by ring
    have e4 := norm_fderiv_field_apply_sq_le_one hD σ y (u n σ y - v σ y)
    have p1 := sq_nonneg ‖transportPart P (u n) σ y - g σ y‖
    have p2 := secondDerivSq_nonneg (secondDerivField (u n) σ y - H σ y)
    have p3 := matSq_nonneg (gradField (u n) σ y - G σ y)
    have p4 : 0 ≤ ‖u n σ y - v σ y‖ ^ 2 / (1 + ‖y‖) ^ 2 := by positivity
    have q1 : 0 ≤ |D| ^ 2 := by positivity
    have q2 : 0 ≤ D ^ 2 := by positivity
    simp only [hf, hC]
    nlinarith [mul_nonneg q1 p3, mul_nonneg q2 p4, mul_nonneg q1 p1, mul_nonneg q1 p2, mul_nonneg q1 p4,
      mul_nonneg q2 p1, mul_nonneg q2 p2, mul_nonneg q2 p3]
  have hm : ∀ n, IsPerturbation ∅ P (u n) (gradField (u n)) (secondDerivField (u n)) (transportPart P (u n)) :=
    fun n => hSP P (u n) (hu.1 n)
  have hr : Continuous (fun z : ℝ × Space => (1 + ‖z.2‖) ^ 2) := by fun_prop
  have m1 : ∀ n, AEMeasurable (fun z : ℝ × Space => ‖transportPart P (u n) z.1 z.2 - g z.1 z.2‖ ^ 2) volume :=
    fun n => ((hm n).measurable_derivative.sub hv.measurable_derivative).norm.aemeasurable.pow_const 2
  have m2 : ∀ n, AEMeasurable (fun z : ℝ × Space => secondDerivSq (secondDerivField (u n) z.1 z.2 - H z.1 z.2)) volume :=
    fun n => (continuous_secondDerivSq.comp_aestronglyMeasurable
      ((hm n).measurable_secondDeriv.sub hv.measurable_secondDeriv)).aemeasurable
  have m3 : ∀ n, AEMeasurable (fun z : ℝ × Space => matSq (gradField (u n) z.1 z.2 - G z.1 z.2)) volume :=
    fun n => (continuous_matNorm.comp_aestronglyMeasurable
      ((hm n).measurable_gradient.sub hv.measurable_gradient)).aemeasurable
  have m4 : ∀ n, AEMeasurable (fun z : ℝ × Space => ‖u n z.1 z.2 - v z.1 z.2‖ ^ 2 / (1 + ‖z.2‖) ^ 2) volume :=
    fun n => (((hm n).measurable_velocity.sub hv.measurable_velocity).norm.aemeasurable.pow_const 2).div
      hr.aemeasurable
  have hsplit : ∀ n, periodLIntegral (f n) =
      periodLIntegral (fun σ y => ‖transportPart P (u n) σ y - g σ y‖ ^ 2)
      + periodLIntegral (fun σ y => secondDerivSq (secondDerivField (u n) σ y - H σ y))
      + periodLIntegral (fun σ y => matSq (gradField (u n) σ y - G σ y))
      + periodLIntegral (fun σ y => ‖u n σ y - v σ y‖ ^ 2 / (1 + ‖y‖) ^ 2) := fun n => by
    rw [hf]
    rw [periodLIntegral_add (f := fun σ y => ‖transportPart P (u n) σ y - g σ y‖ ^ 2
        + secondDerivSq (secondDerivField (u n) σ y - H σ y) + matSq (gradField (u n) σ y - G σ y))
      (g := fun σ y => ‖u n σ y - v σ y‖ ^ 2 / (1 + ‖y‖) ^ 2) (((m1 n).add (m2 n)).add (m3 n)) (m4 n)
      (fun σ y => by have := secondDerivSq_nonneg (secondDerivField (u n) σ y - H σ y);
                     have := matSq_nonneg (gradField (u n) σ y - G σ y); positivity)
      (fun σ y => by positivity)]
    rw [periodLIntegral_add (f := fun σ y => ‖transportPart P (u n) σ y - g σ y‖ ^ 2
        + secondDerivSq (secondDerivField (u n) σ y - H σ y))
      (g := fun σ y => matSq (gradField (u n) σ y - G σ y)) ((m1 n).add (m2 n)) (m3 n)
      (fun σ y => by have := secondDerivSq_nonneg (secondDerivField (u n) σ y - H σ y); positivity)
      (fun σ y => matSq_nonneg _)]
    rw [periodLIntegral_add (f := fun σ y => ‖transportPart P (u n) σ y - g σ y‖ ^ 2)
      (g := fun σ y => secondDerivSq (secondDerivField (u n) σ y - H σ y)) (m1 n) (m2 n)
      (fun σ y => by positivity) (fun σ y => secondDerivSq_nonneg _)]
  have hsum : Tendsto (fun n => periodLIntegral (f n)) atTop (𝓝 0) := by
    simp only [hsplit]
    have := ((hu.2.2.2.2.add hu.2.2.1).add hu.2.1).add hu.2.2.2.1
    simpa using this
  have hup : Tendsto (fun n => ENNReal.ofReal C * periodLIntegral (f n)) atTop (𝓝 0) := by
    have := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal C) hsum (Or.inr ENNReal.ofReal_ne_top)
    simpa using this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup (fun n => bot_le)
    (fun n => periodLIntegral_le_mul hC0 (hpt n))

section Pairing

open Coercive.Internal.DensityPassage
open Coercive.ModeL2Internal (IsSquareField)
open Coercive.PairingSplitInternal (square_add square_lin pairing_add_left pairing_lin_left normSq_add periodNorm_congr
  pairing_test_integrable_split testField_square)

theorem rightSide_spaceTime_one {k : ℕ} {Γ : Set Symmetry} {P : ℝ}
    {W : ℝ → Space → Space} {act : Fin k → ℝ → Space → Space} (κ : Fin k → ℝ)
    {v : ℝ → Space → Space} {G : ℝ → Space → (Space →L[ℝ] Space)}
    {H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)} {g : ℝ → Space → Space}
    (hv : IsPerturbation Γ P v G H g) (hW : ContDiff ℝ 1 (fun z : ℝ × Space => W z.1 z.2))
    (hWp : IsTimePeriodic W)
    (hWdecay : ∃ D, ∀ σ y, ∀ j ≤ 1, ‖iteratedFDeriv ℝ j (W σ) y‖ ≤ D / (1 + ‖y‖) ^ (j + 1))
    (hactm : ∀ i, AEStronglyMeasurable (fun z : ℝ × Space => act i z.1 z.2) volume)
    (hactp : ∀ i, IsTimePeriodic (act i))
    (hact2 : ∀ i, periodLIntegral (fun σ y => ‖act i σ y‖ ^ 2) < ⊤)
    (hvw : periodLIntegral (fun σ y => ‖v σ y‖ ^ 2 / (1 + ‖y‖) ^ 2) < ⊤)
    {F : ℝ → Space → Space} (hFm : AEStronglyMeasurable (fun z : ℝ × Space => F z.1 z.2) volume)
    (hFp : IsTimePeriodic F) (hF2 : periodLIntegral (fun σ y => ‖F σ y‖ ^ 2) < ⊤)
    (hF : IsRightSide W act κ v G g F) {φ : ℝ → Space → Space} (hφ : IsSpaceTimeTestField φ) :
    Integrable (fun z : ℝ × Space =>
        inner ℝ (F z.1 z.2 - rightSideLimit W act κ v G H g z.1 z.2) (φ z.1 z.2)) ∧
      ∫ z : ℝ × Space, inner ℝ (F z.1 z.2 - rightSideLimit W act κ v G H g z.1 z.2) (φ z.1 z.2) = 0 := by
  set R := rightSideLimit W act κ v G H g with hRdef
  obtain ⟨hRm, hR2⟩ := rightSideLimit_memL2_one κ hv hW hWdecay hactm hact2 hvw
  have hRp : IsTimePeriodic R := rightSideLimit_periodic κ hv hWp hactp
  have hFi : Integrable (fun z : ℝ × Space => inner ℝ (F z.1 z.2) (φ z.1 z.2)) :=
    integrable_inner_of_periodic hFm hFp hF2
      (ψ := fun z : ℝ × Space => φ z.1 z.2) hφ.1.continuous hφ.2.1
  have hRi : Integrable (fun z : ℝ × Space => inner ℝ (R z.1 z.2) (φ z.1 z.2)) :=
    integrable_inner_of_periodic hRm hRp hR2
      (ψ := fun z : ℝ × Space => φ z.1 z.2) hφ.1.continuous hφ.2.1
  obtain ⟨hfi, htr, hibp⟩ := matInner_integral_eq hv hφ.1 hφ.2.1
  have e : ∀ z : ℝ × Space, inner ℝ (g z.1 z.2 + G z.1 z.2 (W z.1 z.2) + fderiv ℝ (W z.1) z.2 (v z.1 z.2)
        + ∑ i, κ i • act i z.1 z.2) (φ z.1 z.2) + matInner (G z.1 z.2) (fderiv ℝ (φ z.1) z.2)
      = (inner ℝ (R z.1 z.2) (φ z.1 z.2) + inner ℝ (secondDerivTrace (H z.1 z.2)) (φ z.1 z.2))
        + matInner (G z.1 z.2) (fderiv ℝ (φ z.1) z.2) := by
    intro z
    rw [← inner_add_left]
    congr 2
    simp only [hRdef, rightSideLimit]
    abel
  have hrs : ∫ z : ℝ × Space, inner ℝ (F z.1 z.2) (φ z.1 z.2) =
      ∫ z : ℝ × Space, ((inner ℝ (R z.1 z.2) (φ z.1 z.2) + inner ℝ (secondDerivTrace (H z.1 z.2)) (φ z.1 z.2))
        + matInner (G z.1 z.2) (fderiv ℝ (φ z.1) z.2)) := by
    rw [hF φ hφ]
    exact integral_congr_ae (ae_of_all _ e)
  rw [integral_add (f := fun z : ℝ × Space => inner ℝ (R z.1 z.2) (φ z.1 z.2)
      + inner ℝ (secondDerivTrace (H z.1 z.2)) (φ z.1 z.2)) (hRi.add htr) hfi, integral_add hRi htr, hibp] at hrs
  have es : (fun z : ℝ × Space => inner ℝ (F z.1 z.2 - R z.1 z.2) (φ z.1 z.2)) =
      fun z => inner ℝ (F z.1 z.2) (φ z.1 z.2) - inner ℝ (R z.1 z.2) (φ z.1 z.2) :=
    funext fun z => inner_sub_left _ _ _
  rw [es]
  refine ⟨hFi.sub hRi, ?_⟩
  rw [integral_sub hFi hRi, hrs]
  ring

theorem rightSide_orthogonal_periodic_one {k : ℕ} {Γ : Set Symmetry} {P : ℝ}
    {W : ℝ → Space → Space} {act : Fin k → ℝ → Space → Space} (κ : Fin k → ℝ)
    {v : ℝ → Space → Space} {G : ℝ → Space → (Space →L[ℝ] Space)}
    {H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)} {g : ℝ → Space → Space}
    (hv : IsPerturbation Γ P v G H g) (hW : ContDiff ℝ 1 (fun z : ℝ × Space => W z.1 z.2))
    (hWp : IsTimePeriodic W)
    (hWdecay : ∃ D, ∀ σ y, ∀ j ≤ 1, ‖iteratedFDeriv ℝ j (W σ) y‖ ≤ D / (1 + ‖y‖) ^ (j + 1))
    (hactm : ∀ i, AEStronglyMeasurable (fun z : ℝ × Space => act i z.1 z.2) volume)
    (hactp : ∀ i, IsTimePeriodic (act i))
    (hact2 : ∀ i, periodLIntegral (fun σ y => ‖act i σ y‖ ^ 2) < ⊤)
    (hvw : periodLIntegral (fun σ y => ‖v σ y‖ ^ 2 / (1 + ‖y‖) ^ 2) < ⊤)
    {F : ℝ → Space → Space} (hFm : AEStronglyMeasurable (fun z : ℝ × Space => F z.1 z.2) volume)
    (hFp : IsTimePeriodic F) (hF2 : periodLIntegral (fun σ y => ‖F σ y‖ ^ 2) < ⊤)
    (hF : IsRightSide W act κ v G g F) (ψ : ℝ → Space → Space) (hψ : IsPeriodicTestField ψ) :
    ∫ σ in Set.Icc (0 : ℝ) 1, ∫ y,
      inner ℝ (F σ y - rightSideLimit W act κ v G H g σ y) (ψ σ y) = 0 := by
  have hRp := rightSideLimit_periodic κ hv hWp hactp
  have hDp : IsTimePeriodic (fun σ y => F σ y - rightSideLimit W act κ v G H g σ y) := fun σ y => by
    simp only [hFp σ y, hRp σ y]
  obtain ⟨hi, h0⟩ := rightSide_spaceTime_one κ hv hW hWp hWdecay hactm hactp hact2 hvw hFm hFp hF2 hF
    (cutoff_isSpaceTimeTestField hψ)
  rw [← integral_cutoff_eq (D := fun σ y => F σ y - rightSideLimit W act κ v G H g σ y) hDp hψ.2.1 hi]
  exact h0

/-- A weak right side `F` and the field `rightSideLimit` have the same pairing with a multiplier
field `M`. If `SolenoidalModeHolds` holds, `F` is a periodic square integrable right side in the
sense of `IsRightSide`, and `M` is periodic, square integrable and orthogonal to the gradients of
periodic test potentials, then `periodPairing F M = periodPairing (rightSideLimit W act κ v G H g)
M`. The proof shows by `rightSide_orthogonal_periodic_one` that `F - rightSideLimit` has integral
zero against every periodic test field, so its pairing with `M` vanishes by
`pairing_eq_zero_of_orthogonal`. -/
theorem pairing_rightSideLimit_eq_one (hSolenoidal : SolenoidalModeHolds) {k : ℕ} {Γ : Set Symmetry} {P : ℝ}
    {W : ℝ → Space → Space} {act : Fin k → ℝ → Space → Space} (κ : Fin k → ℝ)
    {v : ℝ → Space → Space} {G : ℝ → Space → (Space →L[ℝ] Space)}
    {H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)} {g : ℝ → Space → Space}
    (hv : IsPerturbation Γ P v G H g) (hW : ContDiff ℝ 1 (fun z : ℝ × Space => W z.1 z.2))
    (hWp : IsTimePeriodic W)
    (hWdecay : ∃ D, ∀ σ y, ∀ j ≤ 1, ‖iteratedFDeriv ℝ j (W σ) y‖ ≤ D / (1 + ‖y‖) ^ (j + 1))
    (hactm : ∀ i, AEStronglyMeasurable (fun z : ℝ × Space => act i z.1 z.2) volume)
    (hactp : ∀ i, IsTimePeriodic (act i))
    (hact2 : ∀ i, periodLIntegral (fun σ y => ‖act i σ y‖ ^ 2) < ⊤)
    (hvw : periodLIntegral (fun σ y => ‖v σ y‖ ^ 2 / (1 + ‖y‖) ^ 2) < ⊤)
    {F : ℝ → Space → Space} (hFm : AEStronglyMeasurable (fun z : ℝ × Space => F z.1 z.2) volume)
    (hFp : IsTimePeriodic F) (hF2 : periodLIntegral (fun σ y => ‖F σ y‖ ^ 2) < ⊤)
    (hF : IsRightSide W act κ v G g F) {M : ℝ → Space → Space}
    (hMm : AEStronglyMeasurable (fun z : ℝ × Space => M z.1 z.2) volume) (hMp : IsTimePeriodic M)
    (hM2 : periodLIntegral (fun σ y => ‖M σ y‖ ^ 2) < ⊤)
    (hMg : ∀ q, IsPeriodicTestPotential q →
      ∫ σ in Set.Icc (0 : ℝ) 1, ∫ y, inner ℝ (M σ y) (gradientAt (q σ) y) = 0) :
    periodPairing F M = periodPairing (rightSideLimit W act κ v G H g) M := by
  set R := rightSideLimit W act κ v G H g with hRdef
  obtain ⟨hRm, hR2⟩ := rightSideLimit_memL2_one κ hv hW hWdecay hactm hact2 hvw
  have hR : IsSquareField R := ⟨hRm, rightSideLimit_periodic κ hv hWp hactp, hR2⟩
  have hFs : IsSquareField F := ⟨hFm, hFp, hF2⟩
  have hMs : IsSquareField M := ⟨hMm, hMp, hM2⟩
  have hD := square_lin hFs hR 1 (-1)
  have eD : (fun σ y => (1 : ℝ) • F σ y + (-1 : ℝ) • R σ y) = fun σ y => F σ y - R σ y := by
    funext σ y
    simp [sub_eq_add_neg]
  rw [eD] at hD
  have h0 := pairing_eq_zero_of_orthogonal hSolenoidal hD
    (rightSide_orthogonal_periodic_one κ hv hW hWp hWdecay hactm hactp hact2 hvw hFm hFp hF2 hF) hMs hMg
  have eF : periodPairing F M = periodPairing (fun σ y => (F σ y - R σ y) + R σ y) M := by
    congr 1
    funext σ y
    simp
  rw [eF, pairing_add_left hD hR hMs, h0, zero_add]

end Pairing

end Internal.PassageRight

end CoerciveWeak

end Breakdown
