/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.TopStatements
import PDE.Analysis.Scalar.Inequalities

/-!
# The pairing of an actuator with a multiplier field: the two halves joined

A multiplier field `M` is defined by pairings with smooth divergence-free test fields, but the
coercive clause needs its pairing with the actuators of a certificate.
`Breakdown.CertCell.actuatorPairing_of_solenoidal_and_gradient` proves `ActuatorPairingHolds`, the
formula `periodPairing b M = multiplierRight w v G H b` for a field `b` with
`Instance.ActuatorFacts w b`, from two hypotheses. They are the formula for `C¹` divergence-free
fields `ψ` of period one with bounded support, and such a `ψ` within `ε` of `b` on both sides of the
formula, for every `ε > 0`. `NavierStokes.Unforced.CertCell.CellLayerConclusion` supplies both.

## Motivation

A multiplier field `M` of the coercive estimate is defined by its pairings with smooth,
divergence-free test fields of period one. The rest inequality of the coercive clause also
needs the pairing of `M` with the actuators, the auxiliary forces of a certificate, which are
neither smooth nor divergence free. This module joins the two steps that carry the pairing
formula over to an actuator. It serves the coercive clause in the cell layer
(question `unforced`), chain cell.

## The idea

Two statements are taken as hypotheses. First, the formula
`⟨ψ, M⟩ = multiplierRight w v G H ψ` for every divergence-free field `ψ` of class `C¹`, of
period one and with bounded support in space. Second, for an actuator `b` and every `ε > 0`
such a `ψ` exists whose two sides of the formula are within `ε` of those of `b`. Two numbers
that are, for every `ε`, within `ε` of a pair of equal numbers are equal.

## Main results

* **all** `Breakdown.CertCell.actuatorPairing_of_solenoidal_and_gradient`: from the two
  statements above, each for all piece weights that are admissible in the weak sense, all
  perturbations and all multiplier fields, the proposition `ActuatorPairingHolds`: for every
  field `b` with `Instance.ActuatorFacts w b`,
  `periodPairing b M = multiplierRight w v G H b`.

The module has one private lemma besides, on two real numbers.

## Relations

`Breakdown.CertCell.ActuatorPairingHolds` is stated in
`NavierStokes.Unforced.CertCell.TopStatements`. The two hypotheses are proved by
`Breakdown.CertCell.multiplierField_pairing_of_solenoidal` and
`Breakdown.CertCell.multiplierField_pairing_gradient_part`.
`NavierStokes.Unforced.CertCell.CellLayerConclusion` applies the theorem to them and obtains
`Breakdown.CertCell.actuatorPairing_holds`, which `Breakdown.CertCell.rowRestClause_of_halfPlane`
uses.

## What stays open

Nothing in the pairing itself: the two hypotheses of the theorem are proved in the two
modules named above. That the weights are admissible and that a field has the properties
`ActuatorFacts` are hypotheses of the statement, which the conditions of a cell system supply.
-/

open PDE.Analysis

@[expose] public section

noncomputable section

namespace Breakdown

namespace CertCell

/-- If the pairing formula holds for divergence-free fields of class `C¹` and actuators are limits
of such fields, then `ActuatorPairingHolds`. That is,
`periodPairing b M = multiplierRight w v G H b` for every `b` with `Instance.ActuatorFacts w b`, all
piece weights `w` that are admissible in the weak sense, all perturbations and all multiplier fields
`M`. The first hypothesis is `periodPairing ψ M = multiplierRight w v G H ψ` for every
divergence-free `ψ` of class `C¹`, of period one, with bounded support; the second gives, for every
`ε > 0`, such a `ψ` whose two sides are within `ε` of those of `b`. -/
theorem actuatorPairing_of_solenoidal_and_gradient
    (hSol : ∀ {C : Type} {nE nM : ℕ} (w : PieceWeights C nE nM) (P : ℝ) (h : HarmonicBounds)
      (wt : Space → ℝ) (Γ : Set Symmetry) (W : ℝ → Space → Space)
      (HW : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) {w₀ epsSup epsGradSup ratio : ℝ},
      CoerciveWeak.IsAdmissibleWeak w P h wt W HW w₀ epsSup epsGradSup ratio →
      ∀ (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
        (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (g : ℝ → Space → Space),
      IsPerturbation Γ P v G H g → ∀ (M : ℝ → Space → Space), w.IsMultiplierField v G H M →
      ∀ (ψ : ℝ → Space → Space), ContDiff ℝ 1 (fun z : ℝ × Space => ψ z.1 z.2) →
      IsTimePeriodic ψ → (∃ R, ∀ σ y, R < ‖y‖ → ψ σ y = 0) →
      (∀ σ y, divergenceAt (ψ σ) y = 0) → periodPairing ψ M = multiplierRight w v G H ψ)
    (hGrad : ∀ {C : Type} {nE nM : ℕ} (w : PieceWeights C nE nM) (P : ℝ) (h : HarmonicBounds)
      (wt : Space → ℝ) (Γ : Set Symmetry) (W : ℝ → Space → Space)
      (HW : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) {w₀ epsSup epsGradSup ratio : ℝ},
      CoerciveWeak.IsAdmissibleWeak w P h wt W HW w₀ epsSup epsGradSup ratio →
      ∀ (b : ℝ → Space → Space), Instance.ActuatorFacts w b →
      ∀ (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
        (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (g : ℝ → Space → Space),
      IsPerturbation Γ P v G H g → ∀ (M : ℝ → Space → Space), w.IsMultiplierField v G H M →
      ∀ ε : ℝ, 0 < ε → ∃ ψ : ℝ → Space → Space, ContDiff ℝ 1 (fun z : ℝ × Space => ψ z.1 z.2) ∧
        IsTimePeriodic ψ ∧ (∃ R, ∀ σ y, R < ‖y‖ → ψ σ y = 0) ∧ (∀ σ y, divergenceAt (ψ σ) y = 0) ∧
        |periodPairing b M - periodPairing ψ M| +
          |multiplierRight w v G H b - multiplierRight w v G H ψ| < ε) :
    ActuatorPairingHolds := by
  intro C nE nM w P h wt Γ W HW w₀ epsSup epsGradSup ratio hw b hb v G H g hv M hM
  refine eq_of_forall_exists_abs_sub_lt ?_
  intro ε hε
  obtain ⟨ψ, hψ, hper, hsupp, hdiv, hlt⟩ := hGrad w P h wt Γ W HW hw b hb v G H g hv M hM ε hε
  exact ⟨periodPairing ψ M, multiplierRight w v G H ψ,
    hSol w P h wt Γ W HW hw v G H g hv M hM ψ hψ hper hsupp hdiv, hlt⟩

end CertCell

end Breakdown
