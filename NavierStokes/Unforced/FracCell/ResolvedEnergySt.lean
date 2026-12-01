/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.CellDataDefs

/-!
# Statements for the resolved energy bound of a cell

These are the propositions shared by the modules that prove the resolved energy bound of a cell,
stated without proof. `Breakdown.CellCert.CellAnalysis.ResolvedComponentStatement` is the bound for
one function `F` with weak derivatives `Fr`, `Fz` and angular part `h`: the radial, height and
angular energies plus the tail terms are at most `∫ r (|Fr|² + |h|² + |Fz|²)` over the rectangle.
The others say that `comboGrad` and `comboThird` are square integrable and integrate by parts in `r`
and `z`, and two are orthogonality statements. `NavierStokes.Unforced.FracCell.ResolvedEnergy` uses
them.

## Motivation

The resolved energy bound of a cell is proved in several modules that do not import each
other's proofs. This module states the propositions that they share: three facts on the modes
of a field of second order, two orthogonality statements and the bound for one scalar
component. It serves the analogue with fractional dissipation (the bound for one cell of the
fractional cell system), and the cell layer of the unforced chain uses the definitions too
(question `unforced`).

## The idea

A field of second order has gradient modes `G_ab` and modes `H_abc` of the second derivative
in the cylindrical frame, functions of `(r, z)`. For a matrix `κ` of coefficients, `comboGrad`
is `∑ κ_ab G_ab` and `comboThird` is `∑ κ_ab H_abc`. The index `c = 0` is the radial
derivative, `c = 2` the height derivative, and `c = 1` the angular one. The statements say that
these combinations are square integrable with the weights of the cell, that the modes of `H`
are weak derivatives of the modes of `G` on the rectangle, and what the bound for one scalar
function with such derivatives is.

## Main results

Apart from the basic lemmas of its last section, the module has only definitions.

* **definition** `Breakdown.CellCert.CellAnalysis.comboGrad`,
  `Breakdown.CellCert.CellAnalysis.comboThird`: the combinations `∑ κ_ab gradMode m n G a b` and
  `∑ κ_ab modeThird m n H a b c`.
* **definition** `Breakdown.CellCert.CellAnalysis.ModeSquareIntegrableStatement`: for a valid
  box and a field of second order, `comboGrad` is measurable with `w |·|²` integrable on the
  rectangle, and each `comboThird` is measurable with `r |·|²` integrable (`w` the line weight).
* **definition** `Breakdown.CellCert.CellAnalysis.ModeRadialPartsStatement`: for `ψ` of class
  `C¹` that vanishes on the two radial sides, `∫ w T₀ ψ = -∫ comboGrad · ∂_r (w ψ)` over the
  rectangle, `T₀ = comboThird κ m n H 0`.
* **definition** `Breakdown.CellCert.CellAnalysis.ModeHeightPartsStatement`: for `ψ` of class
  `C¹` that vanishes on the sides `z = z₁`, `z = z₂`, `∫ w T₂ ψ = -∫ w comboGrad · ∂_z ψ`.
* **definition** `Breakdown.CellCert.CellAnalysis.RadialCrossStatement`,
  `Breakdown.CellCert.CellAnalysis.HeightCrossStatement`: for a function `F` with a weak radial
  (height) derivative, the derivative of `K.proj Q Q F` is orthogonal to the rest of the
  derivative for the weight `w (1 - ρ²)` (respectively `w (1 - ζ²)`).
* **definition** `Breakdown.CellCert.CellAnalysis.ResolvedComponentStatement`: for a function
  `F` with weak derivatives `Fr`, `Fz` and an angular part `h`, the radial, height and angular
  energies plus the tail terms are at most `∫ r (|Fr|² + |h|² + |Fz|²)` over the rectangle.
* **general lemma** `Breakdown.CellCert.CellAnalysis.combo_oneHot`, in the last section of the file:
  basic facts that several modules use. Each has its own docstring.

## Relations

The module uses the energies of `NavierStokes.Unforced.FracCell.CellDataDefs`. The statements
are proved in `NavierStokes.Unforced.FracCell.ModeSquareIntegrable`,
`NavierStokes.Unforced.FracCell.ModeRadialPartsA`, `NavierStokes.Unforced.FracCell.ModeHeightParts`,
`NavierStokes.Unforced.FracCell.ResolvedEnergyCross` and
`NavierStokes.Unforced.FracCell.ResolvedEnergyCore`, and used by
`NavierStokes.Unforced.FracCell.ResolvedEnergy` and `NavierStokes.Unforced.FracCell.SharpCoefTail`.
The combinations `comboGrad` and `comboThird` are used by 17 modules, among them
`NavierStokes.Unforced.CertCell.CellCalculusStatements` and
`NavierStokes.Unforced.CertCell.LabelModeFacts`.

## What stays open

The module states propositions and proves none. A name that ends in `Statement` is a
proposition, not a proof.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace Breakdown

namespace CellCert

namespace CellAnalysis

open SteadyCert Assembly

def comboGrad (κ : Fin 3 → Fin 3 → ℂ) (m : ℕ) (n : ℤ) (G : Space → (Space →L[ℝ] Space)) (p : ℝ × ℝ) : ℂ :=
  ∑ a : Fin 3, ∑ b : Fin 3, κ a b * gradMode m n G a b p

def comboThird (κ : Fin 3 → Fin 3 → ℂ) (m : ℕ) (n : ℤ) (H : Space → (Space →L[ℝ] Space →L[ℝ] Space))
    (c : Fin 3) (p : ℝ × ℝ) : ℂ :=
  ∑ a : Fin 3, ∑ b : Fin 3, κ a b * modeThird m n H a b c p

def ModeSquareIntegrableStatement : Prop :=
  ∀ (K : CellBox), IsCellBox K → ∀ (m : ℕ) (v : Space → Space) (G : Space → (Space →L[ℝ] Space))
    (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)), IsSecondOrderField m v G H →
      ∀ (n : ℤ) (κ : Fin 3 → Fin 3 → ℂ),
        AEStronglyMeasurable (comboGrad κ m n G) (volume.restrict K.rect) ∧
        IntegrableOn (fun p => K.lineWeight p.1 * ‖comboGrad κ m n G p‖ ^ 2) K.rect ∧
        ∀ c : Fin 3, AEStronglyMeasurable (comboThird κ m n H c) (volume.restrict K.rect) ∧
          IntegrableOn (fun p => p.1 * ‖comboThird κ m n H c p‖ ^ 2) K.rect

def ModeRadialPartsStatement : Prop :=
  ∀ (K : CellBox), IsCellBox K → ∀ (m : ℕ) (v : Space → Space) (G : Space → (Space →L[ℝ] Space))
    (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)), IsSecondOrderField m v G H →
      ∀ (n : ℤ) (κ : Fin 3 → Fin 3 → ℂ) (ψ : ℝ × ℝ → ℂ), ContDiff ℝ 1 ψ →
        (∀ z, ψ (K.r₁, z) = 0) → (∀ z, ψ (K.r₂, z) = 0) →
          ∫ p in K.rect, (K.lineWeight p.1 : ℂ) * comboThird κ m n H 0 p * ψ p
            = -∫ p in K.rect, comboGrad κ m n G p *
                CellBox.radialDeriv (fun p => (K.lineWeight p.1 : ℂ) * ψ p) p

def ModeHeightPartsStatement : Prop :=
  ∀ (K : CellBox), IsCellBox K → ∀ (m : ℕ) (v : Space → Space) (G : Space → (Space →L[ℝ] Space))
    (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)), IsSecondOrderField m v G H →
      ∀ (n : ℤ) (κ : Fin 3 → Fin 3 → ℂ) (ψ : ℝ × ℝ → ℂ), ContDiff ℝ 1 ψ →
        (∀ r, ψ (r, K.z₁) = 0) → (∀ r, ψ (r, K.z₂) = 0) →
          ∫ p in K.rect, (K.lineWeight p.1 : ℂ) * comboThird κ m n H 2 p * ψ p
            = -∫ p in K.rect, (K.lineWeight p.1 : ℂ) * comboGrad κ m n G p * CellBox.heightDeriv ψ p

def RadialCrossStatement : Prop :=
  ∀ (K : CellBox), IsCellBox K → ∀ (Q : ℕ) (F Fr : ℝ × ℝ → ℂ),
    AEStronglyMeasurable F (volume.restrict K.rect) → AEStronglyMeasurable Fr (volume.restrict K.rect) →
    IntegrableOn (fun p => K.lineWeight p.1 * ‖F p‖ ^ 2) K.rect →
    IntegrableOn (fun p => p.1 * ‖Fr p‖ ^ 2) K.rect →
    (∀ ψ : ℝ × ℝ → ℂ, ContDiff ℝ 1 ψ → (∀ z, ψ (K.r₁, z) = 0) → (∀ z, ψ (K.r₂, z) = 0) →
        ∫ p in K.rect, (K.lineWeight p.1 : ℂ) * Fr p * ψ p
          = -∫ p in K.rect, F p * CellBox.radialDeriv (fun p => (K.lineWeight p.1 : ℂ) * ψ p) p) →
    K.pairOn (fun p => K.lineWeight p.1 * (1 - K.refR p.1 ^ 2))
      (fun p => Fr p - CellBox.radialDeriv (K.proj Q Q F) p) (CellBox.radialDeriv (K.proj Q Q F)) = 0

def HeightCrossStatement : Prop :=
  ∀ (K : CellBox), IsCellBox K → ∀ (Q : ℕ) (F Fz : ℝ × ℝ → ℂ),
    AEStronglyMeasurable F (volume.restrict K.rect) → AEStronglyMeasurable Fz (volume.restrict K.rect) →
    IntegrableOn (fun p => K.lineWeight p.1 * ‖F p‖ ^ 2) K.rect →
    IntegrableOn (fun p => p.1 * ‖Fz p‖ ^ 2) K.rect →
    (∀ ψ : ℝ × ℝ → ℂ, ContDiff ℝ 1 ψ → (∀ r, ψ (r, K.z₁) = 0) → (∀ r, ψ (r, K.z₂) = 0) →
        ∫ p in K.rect, (K.lineWeight p.1 : ℂ) * Fz p * ψ p
          = -∫ p in K.rect, (K.lineWeight p.1 : ℂ) * F p * CellBox.heightDeriv ψ p) →
    K.pairOn (fun p => K.lineWeight p.1 * (1 - K.refZ p.2 ^ 2))
      (fun p => Fz p - CellBox.heightDeriv (K.proj Q Q F) p) (CellBox.heightDeriv (K.proj Q Q F)) = 0

/-- The proposition that in a cell box the radial, height and angular energies plus the tail terms
are at most `∫ r (|Fr|² + |h|² + |Fz|²)` over its rectangle. Here `Fr` and `Fz` are weak derivatives
of `F` in `r` and in `z`, tested with `C¹` functions that vanish on the two sides, and `h` is an
angular part. The box `K` is valid (`IsCellBox K`), the four functions are almost everywhere
strongly measurable with `K.lineWeight |F|²`, `r |Fr|²`, `r |Fz|²` and `r |h|²` integrable on the
rectangle, and `n = 0` when the cell is at the axis. -/
def ResolvedComponentStatement : Prop :=
  ∀ (K : CellBox), IsCellBox K → ∀ (Q q : ℕ) (n : ℤ), (K.IsAxis → n = 0) →
    ∀ (F Fr Fz h : ℝ × ℝ → ℂ),
      AEStronglyMeasurable F (volume.restrict K.rect) → AEStronglyMeasurable Fr (volume.restrict K.rect) →
      AEStronglyMeasurable Fz (volume.restrict K.rect) → AEStronglyMeasurable h (volume.restrict K.rect) →
      IntegrableOn (fun p => K.lineWeight p.1 * ‖F p‖ ^ 2) K.rect →
      IntegrableOn (fun p => p.1 * ‖Fr p‖ ^ 2) K.rect →
      IntegrableOn (fun p => p.1 * ‖Fz p‖ ^ 2) K.rect →
      IntegrableOn (fun p => p.1 * ‖h p‖ ^ 2) K.rect →
      (∀ ψ : ℝ × ℝ → ℂ, ContDiff ℝ 1 ψ → (∀ z, ψ (K.r₁, z) = 0) → (∀ z, ψ (K.r₂, z) = 0) →
          ∫ p in K.rect, (K.lineWeight p.1 : ℂ) * Fr p * ψ p
            = -∫ p in K.rect, F p * CellBox.radialDeriv (fun p => (K.lineWeight p.1 : ℂ) * ψ p) p) →
      (∀ ψ : ℝ × ℝ → ℂ, ContDiff ℝ 1 ψ → (∀ r, ψ (r, K.z₁) = 0) → (∀ r, ψ (r, K.z₂) = 0) →
          ∫ p in K.rect, (K.lineWeight p.1 : ℂ) * Fz p * ψ p
            = -∫ p in K.rect, (K.lineWeight p.1 : ℂ) * F p * CellBox.heightDeriv ψ p) →
      K.radialEnergy Q q F Fr + K.heightEnergy Q q F Fz + K.angularEnergy Q (fun p => (p.1 : ℂ) * h p)
          + (K.tailGradWeight Q F Fr Fz + K.angularWeight n * K.tailNormSq Q (fun p => (p.1 : ℂ) * h p))
        ≤ ∫ p in K.rect, p.1 * (‖Fr p‖ ^ 2 + ‖h p‖ ^ 2 + ‖Fz p‖ ^ 2)

end CellAnalysis

end CellCert

end Breakdown

/-! ### Lemmas shared by several modules -/

namespace Breakdown.CellCert.CellAnalysis

open MeasureTheory Set in
/-- For the array `κ` that is one at the entry `(a, b)` and zero elsewhere,
`comboThird κ m n H c p = modeThird m n H a b c p`: the combination reduces to a single mode. -/
theorem combo_oneHot (m : ℕ) (n : ℤ) (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)) (a b c : Fin 3)
    (p : ℝ × ℝ) :
    comboThird (fun a' b' => if a' = a ∧ b' = b then (1 : ℂ) else 0) m n H c p = modeThird m n H a b c p := by
  fin_cases a <;> fin_cases b <;> simp [comboThird, Fin.sum_univ_three]

end Breakdown.CellCert.CellAnalysis
