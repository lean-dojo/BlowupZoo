/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.BridgeCreditStatements
public import NavierStokes.Unforced.CertCell.Defs
public import NavierStokes.Unforced.FracCell.FormulaDataDefs
public import NavierStokes.Unforced.FracCell.ResolvedEnergySt
public import NavierStokes.Unforced.CertCell.LocalFieldDefs
public import NavierStokes.Unforced.FracCell.EnergyDefs
public import NavierStokes.Unforced.CertCell.TailStatements
public import NavierStokes.Unforced.CertCell.CouplingStatements
public import NavierStokes.Unforced.CertCell.InstanceStatements
public import NavierStokes.Unforced.CertCell.StatementDefs

/-!
# Statements of the cell calculus: the bound of one cell by a quadratic form

The cell layer bounds the integrals of the densities of a perturbation over one cell by a quadratic
form in finitely many numbers read off the perturbation. We define these numbers and the bound,
state the lemmas of the calculus, and prove `Breakdown.CertCell.CellCalculus.cellFormAssembly_of`:
`EnergyLeafBoundStatement` implies `CellFormAssemblyStatement`. That is, once the energy part of a
cell form is bounded by `energyBudget`, the residual bounds of all cells give `CellFormBoundsHold`.
`Breakdown.CertCell.cellFormAssembly_closed` of `NavierStokes.Unforced.CertCell.CellLayerPartProofs`
applies it.

## Motivation

The cell layer bounds the integrals of the densities of a perturbation over one cell by a
quadratic form in finitely many numbers read off the perturbation: moments of its time
harmonics in the cell and on its faces, and the multipliers. This module defines these
numbers, the terms of the bound and the bound itself, and it states the lemmas of the
calculus. It serves the cell layer, which derives the coercive estimate of an extended
certificate from a cell system (question `unforced`).

## The idea

For a field `f` of period one in time, `harmonicCos ν f = ∫₀¹ cos(2πντ) f(τ) dτ` and
`harmonicSin ν f = −∫₀¹ sin(2πντ) f(τ) dτ` are fields that do not depend on time. For `n + ν`
even, the mode of `f` with the label `harmonicMode ν n` is the angular mode `n` of
`harmonicCos ν f` plus `i` times that of `harmonicSin ν f` (`HarmonicLiftStatement`). So the
calculus of the fractional cell folder, which is for steady fields, applies to each time
harmonic. `harmonicData` is the vector of the data of a cell layout for one harmonic, and
`cellState` collects the data of all resolved labels of a cell, the port variables and the
numbers `κ`, `ζ`. `cellPos` and `cellNeg` are the integrals over the cell of the positive and
the negative part of the densities, summed over all labels, plus the stretch term; `offPos`,
`offNeg` are the same for the off-mode density of the labels that the cell does not resolve.
`IsCellFormBound` is an inequality in `[0, ∞]` between positive and negative parts. When all
terms are finite and the slack, the credit and the `κ` term are nonnegative, it says
`Ψ(state) + slack + credit + offPos − offNeg ≤ cellPos − cellNeg + rowShare + pairShare +
kappaCost Σ κᵢ²`, for every perturbation that satisfies the linearized equation with a
pressure gradient `Pg` and right side `F` almost everywhere (`IsStrongRightSide`). The form
of a cell is split as an energy part `energyLeafForm` plus a residual; the energy part is
bounded by `energyBudget`, and the residual bound is left to the assembly.

## Main results

* **definition** `Breakdown.CertCell.CellCalculus.harmonicCos`,
  `Breakdown.CertCell.CellCalculus.harmonicSin`, `Breakdown.CertCell.CellCalculus.harmonicMode`:
  the two time harmonics of order `ν`, and the label `(n, (n + ν)/2)`.
* **definition** `Breakdown.CertCell.CellCalculus.IsPeriodicSecondOrder`,
  `Breakdown.CertCell.CellCalculus.IsPeriodicPressure`: a periodic velocity with weak gradient
  and weak second derivative, divergence free, with the integrability of a perturbation; a
  periodic field, square integrable on balls over a period, whose time harmonics are gradients.
* **definition** `Breakdown.CertCell.CellCalculus.HarmonicLiftStatement`,
  `Breakdown.CertCell.CellCalculus.HarmonicPressureLiftStatement`: the time harmonics of such
  fields are local fields of second order, and the modes are the angular modes of the
  harmonics as displayed above.
* **definition** `Breakdown.CertCell.CellCalculus.harmonicData`,
  `Breakdown.CertCell.CellCalculus.modeData`, `Breakdown.CertCell.CellCalculus.cellState`: the
  data of a layout for the harmonic `ν`, for a label, and the state vector of a cell.
* **definition** `Breakdown.CertCell.CellCalculus.cellPos`,
  `Breakdown.CertCell.CellCalculus.cellNeg`, `Breakdown.CertCell.CellCalculus.offPos`,
  `Breakdown.CertCell.CellCalculus.offNeg`, `Breakdown.CertCell.CellCalculus.rowShare`,
  `Breakdown.CertCell.CellCalculus.pairShare`, `Breakdown.CertCell.CellCalculus.creditShare`:
  the terms of the bound of one cell.
* **definition** `Breakdown.CertCell.CellCalculus.IsStrongRightSide`: almost everywhere
  `F = g − tr H + couplingField W v G + Σ κᵢ bᵢ + Pg`.
* **definition** `Breakdown.CertCell.CellCalculus.IsCellFormBound`,
  `Breakdown.CertCell.CellCalculus.CellFormBoundsHold`: the bound of one cell for a matrix `Ψ`,
  written with positive and negative parts in `[0, ∞]`; and the bound for every cell with the
  matrices `cellForm K` of a cell calculus entry.
* **definition** `Breakdown.CertCell.CellCalculus.energyBudget`,
  `Breakdown.CertCell.CellCalculus.EnergyLeafBoundStatement`,
  `Breakdown.CertCell.CellCalculus.IsResidualFormBound`,
  `Breakdown.CertCell.CellCalculus.CellFormAssemblyStatement`: the energy that the leaves of a
  cell can spend; the bound of `energyLeafForm` by it; the bound of one cell for `Ψ` plus the
  budget; and the statement that the residual bounds of all cells give `CellFormBoundsHold`.
* **all** `Breakdown.CertCell.CellCalculus.cellFormAssembly_of`: if
  `EnergyLeafBoundStatement` holds, then `CellFormAssemblyStatement` holds.

There are 55 further declarations: the label modes as arrays (`gradArray`, `velArray`,
`slopeAt`), the resolved energies and tails of a label, the statements on relations, side data,
leaf norms and leaf densities, and the row calculus (`RowProfile`, `IsRowProfile`,
`CellRowFormulaStatement`, `RowLowPartStatement`).

* **general lemma** `Breakdown.CertCell.CellCalculus.harmonicMode_label`,
  `Breakdown.CertCell.CellCalculus.cosTuple_negFreq`,
  `Breakdown.CertCell.CellCalculus.sinTuple_negFreq`,
  `Breakdown.CertCell.CellCalculus.sinTuple_at_zero`,
  `Breakdown.CertCell.CellCalculus.harmonicSin_at_zero` and 2 more, in the last section of the file:
  basic facts that several modules use. Each has its own docstring.

## Relations

The module builds on `NavierStokes.Unforced.CertCell.StatementDefs` (mesh, layouts, leaves,
`energyLeafForm`), on the cell layouts and energies of the fractional cell folder
(`NavierStokes.Unforced.FracCell.FormulaDataDefs`, `NavierStokes.Unforced.FracCell.EnergyDefs`)
and on `NavierStokes.Unforced.CertCell.LocalFieldDefs`. The propositions are proved in the
modules `NavierStokes.Unforced.CertCell.HarmonicProfiles`,
`NavierStokes.Unforced.CertCell.HarmonicPressureLift`,
`NavierStokes.Unforced.CertCell.CellRowFormula`, `NavierStokes.Unforced.CertCell.EnergyLeafBound`
and others. `NavierStokes.Unforced.CertCell.TopStatements` uses `CellFormBoundsHold` in
`Breakdown.CertCell.InitialStateHolds`, and
`NavierStokes.Unforced.CertCell.CellLayerPartProofs` uses `cellFormAssembly_of`.

## What stays open

The module states propositions and proves one implication between two of them. The bound of
a cell is not proved here: `cellFormAssembly_of` reduces it to the residual bound of each cell,
which the assembly modules derive from the conditions of a cell system.
-/

@[expose] public section

open MeasureTheory Matrix

noncomputable section

namespace Breakdown

namespace CertCell

namespace CellCalculus

open SteadyCert CellCert CellCert.CellAnalysis CellCert.CellFormula CellCert.Assembly CellCert.CellEnergy LocalField

def harmonicMode (ν n : ℤ) : ℤ × ℤ := (n, (n + ν) / 2)

def harmonicCos (ν : ℤ) {β : Type*} [NormedAddCommGroup β] [NormedSpace ℝ β]
    (f : ℝ → Space → β) (y : Space) : β :=
  ∫ τ in Set.Icc (0 : ℝ) 1, Real.cos (2 * Real.pi * ν * τ) • f τ y

def harmonicSin (ν : ℤ) {β : Type*} [NormedAddCommGroup β] [NormedSpace ℝ β]
    (f : ℝ → Space → β) (y : Space) : β :=
  -∫ τ in Set.Icc (0 : ℝ) 1, Real.sin (2 * Real.pi * ν * τ) • f τ y

def slopeAt (m : ℕ) (ι : ℤ × ℤ) (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space))
    (a b c : Fin 3) (p : ℝ × ℝ) : ℂ :=
  labelHess m ι H p (a, c, b)

def turnedSlopeAt (m : ℕ) (ι : ℤ × ℤ) (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space))
    (a b : Fin 3) (p : ℝ × ℝ) : ℂ :=
  (p.1 : ℂ) * slopeAt m ι H a b 1 p

def gradArray (m : ℕ) (ι : ℤ × ℤ) (G : ℝ → Space → (Space →L[ℝ] Space)) (p : ℝ × ℝ) :
    Fin 3 → Fin 3 → ℂ :=
  fun a b => gradAt m ι G a b p

def velArray (m : ℕ) (ι : ℤ × ℤ) (v : ℝ → Space → Space) (p : ℝ × ℝ) : Fin 3 → ℂ :=
  fun a => velAt m ι v a p

def slopeSq (m : ℕ) (ι : ℤ × ℤ) (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (p : ℝ × ℝ) : ℝ :=
  ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ‖slopeAt m ι H a b c p‖ ^ 2

def curlSlopeSq (m : ℕ) (ι : ℤ × ℤ) (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (p : ℝ × ℝ) : ℝ :=
  ∑ i : Fin 3, ∑ c : Fin 3, ‖curlComp (fun a b => slopeAt m ι H a b c p) i‖ ^ 2

structure IsPeriodicSecondOrder (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
    (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) : Prop where
  measurable_velocity : AEStronglyMeasurable (fun z : ℝ × Space => v z.1 z.2) volume
  measurable_gradient : AEStronglyMeasurable (fun z : ℝ × Space => G z.1 z.2) volume
  measurable_secondDeriv : AEStronglyMeasurable (fun z : ℝ × Space => H z.1 z.2) volume
  periodic_velocity : IsTimePeriodic v
  periodic_gradient : IsTimePeriodic G
  periodic_secondDeriv : IsTimePeriodic H
  weak_gradient : ∀ᵐ σ, IsWeakGradient (v σ) (G σ)
  weak_secondDeriv : ∀ᵐ σ, ∀ j : Fin 3,
    IsWeakGradient (fun y => G σ y (unitVector j)) (fun y => (H σ y).flip (unitVector j))
  divergence_free : ∀ᵐ σ, ∀ᵐ y, ∑ i : Fin 3, (G σ y (unitVector i)) i = 0
  sixth_power_integrated : ∫⁻ σ in Set.Icc (0 : ℝ) 1, (∫⁻ y, ENNReal.ofReal (‖v σ y‖ ^ 6)) ^ ((1 : ℝ) / 6) < ⊤
  gradient_finite : periodLIntegral (fun σ y => matSq (G σ y)) < ⊤
  hessian_finite : periodLIntegral (fun σ y => ∑ i : Fin 3, ∑ j : Fin 3, ‖H σ y (unitVector i) (unitVector j)‖ ^ 2) < ⊤

structure IsPeriodicPressure (Pg : ℝ → Space → Space) : Prop where
  measurable : AEStronglyMeasurable (fun z : ℝ × Space => Pg z.1 z.2) volume
  periodic : IsTimePeriodic Pg
  local_square : ∀ R : ℝ, ∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y in Metric.closedBall (0 : Space) R,
    ENNReal.ofReal (‖Pg σ y‖ ^ 2) < ⊤
  harmonic_gradient : ∀ ν : ℤ, IsGradientField (harmonicCos ν Pg) ∧ IsGradientField (harmonicSin ν Pg)

def HarmonicLiftStatement : Prop :=
  ∀ (m : ℕ) (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
    (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)), IsPeriodicSecondOrder v G H →
    ∀ ν : ℤ,
      IsLocalSecondOrderField (harmonicCos ν v) (harmonicCos ν G) (harmonicCos ν H) ∧
      IsLocalSecondOrderField (harmonicSin ν v) (harmonicSin ν G) (harmonicSin ν H) ∧
      ∀ n : ℤ, Even (n + ν) → ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)), 0 < p.1 →
        (∀ a, velAt m (harmonicMode ν n) v a p
            = modeVec m n (harmonicCos ν v) p.1 p.2 a + Complex.I * modeVec m n (harmonicSin ν v) p.1 p.2 a) ∧
        (∀ a b, gradAt m (harmonicMode ν n) G a b p
            = gradMode m n (harmonicCos ν G) a b p + Complex.I * gradMode m n (harmonicSin ν G) a b p) ∧
        (∀ a b c, slopeAt m (harmonicMode ν n) H a b c p
            = modeThird m n (harmonicCos ν H) a b c p + Complex.I * modeThird m n (harmonicSin ν H) a b c p)

def HarmonicPressureLiftStatement : Prop :=
  ∀ (m : ℕ) (Pg : ℝ → Space → Space), IsPeriodicPressure Pg →
    ∀ ν : ℤ, ∀ n : ℤ, Even (n + ν) → ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)), 0 < p.1 → ∀ a,
      velAt m (harmonicMode ν n) Pg a p
        = modeVec m n (harmonicCos ν Pg) p.1 p.2 a + Complex.I * modeVec m n (harmonicSin ν Pg) p.1 p.2 a

def cosTuple (ν : ℤ) (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
    (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (Pg : ℝ → Space → Space) : FieldTuple 0 :=
  (harmonicCos ν v, harmonicCos ν G, harmonicCos ν H, 0, harmonicCos ν Pg)

def sinTuple (ν : ℤ) (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
    (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (Pg : ℝ → Space → Space) : FieldTuple 0 :=
  (harmonicSin ν v, harmonicSin ν G, harmonicSin ν H, 0, harmonicSin ν Pg)

def harmonicData (L : CellLayout) (ν : ℤ) (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
    (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (Pg : ℝ → Space → Space) : L.Datum → ℂ :=
  fun d => L.trueData (cosTuple ν v G H Pg) d + Complex.I * L.trueData (sinTuple ν v G H Pg) d

def modeData (A : CellModeLayouts) (ι : ℤ × ℤ) (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
    (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (Pg : ℝ → Space → Space) : (A.layout ι).Datum → ℂ :=
  harmonicData (A.layout ι) (labelTime ι) v G H Pg

def HarmonicRelationsStatement : Prop :=
  ∀ (m : ℕ) (K : CellBox) (B : CellBases) (modes : Finset ℤ) (L : CellLayout), IsHarmonicLayout m K B modes L →
    ∀ (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
      (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (Pg : ℝ → Space → Space),
      IsPeriodicSecondOrder v G H → IsPeriodicPressure Pg → ∀ ν : ℤ,
        ∀ ρ : L.RelIndex, ∑ d, L.relationRow ρ d * harmonicData L ν v G H Pg d = 0

def HarmonicSideDataStatement : Prop :=
  ∀ (m : ℕ) (K : CellBox) (B : CellBases) (L : CellLayout), IsHarmonicLayout m K B L.modes L →
    ∀ (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
      (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (Pg : ℝ → Space → Space),
      IsPeriodicSecondOrder v G H → IsPeriodicPressure Pg → ∀ (ν : ℤ) (n : L.modes), Even ((n : ℤ) + ν) →
        (∀ (s : Fin L.segCount) (a : Fin 3) (d : Fin (L.degSide + 2)),
          harmonicData L ν v G H Pg (CellDatum.sideVelocity n s a d)
            = (L.segment s).moment false (fun p => velAt m (harmonicMode ν n) v a p)
                (gradAt m (harmonicMode ν n) G a 0) (gradAt m (harmonicMode ν n) G a 2) (d : ℕ)) ∧
        (∀ (s : Fin L.segCount) (a : Fin 3) (d : Fin (L.degSide + 1)),
          harmonicData L ν v G H Pg (CellDatum.sideGradient n s a d)
            = if (L.segment s).radial then
                (L.segment s).moment true (gradAt m (harmonicMode ν n) G a 0)
                  (slopeAt m (harmonicMode ν n) H a 0 0) (slopeAt m (harmonicMode ν n) H a 0 2) (d : ℕ)
              else (L.segment s).moment true (gradAt m (harmonicMode ν n) G a 2)
                  (slopeAt m (harmonicMode ν n) H a 2 0) (slopeAt m (harmonicMode ν n) H a 2 2) (d : ℕ))

def labelStrainEnergy (K : CellBox) (m : ℕ) (ι : ℤ × ℤ) (Q q : ℕ) (G : ℝ → Space → (Space →L[ℝ] Space))
    (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) : ℝ :=
  ∑ a : Fin 3, ∑ b : Fin 3,
    (K.radialEnergy Q q (gradAt m ι G a b) (slopeAt m ι H a b 0)
      + K.heightEnergy Q q (gradAt m ι G a b) (slopeAt m ι H a b 2)
      + K.angularEnergy Q (turnedSlopeAt m ι H a b))

def labelVorticityEnergy (K : CellBox) (m : ℕ) (ι : ℤ × ℤ) (Q q : ℕ) (G : ℝ → Space → (Space →L[ℝ] Space))
    (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) : ℝ :=
  ∑ i : Fin 3,
    (K.radialEnergy Q q (fun p => curlComp (fun a b => gradAt m ι G a b p) i)
        (fun p => curlComp (fun a b => slopeAt m ι H a b 0 p) i)
      + K.heightEnergy Q q (fun p => curlComp (fun a b => gradAt m ι G a b p) i)
        (fun p => curlComp (fun a b => slopeAt m ι H a b 2 p) i)
      + K.angularEnergy Q (fun p => curlComp (fun a b => turnedSlopeAt m ι H a b p) i))

def labelStrainTail (K : CellBox) (m : ℕ) (ι : ℤ × ℤ) (Q : ℕ) (G : ℝ → Space → (Space →L[ℝ] Space))
    (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) : ℝ :=
  ∑ a : Fin 3, ∑ b : Fin 3,
    (K.tailGradWeight Q (gradAt m ι G a b) (slopeAt m ι H a b 0) (slopeAt m ι H a b 2)
      + CellBox.angularWeight K ι.1 * K.tailNormSq Q (turnedSlopeAt m ι H a b))

def labelVorticityTail (K : CellBox) (m : ℕ) (ι : ℤ × ℤ) (Q : ℕ) (G : ℝ → Space → (Space →L[ℝ] Space))
    (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) : ℝ :=
  ∑ i : Fin 3,
    (K.tailGradWeight Q (fun p => curlComp (fun a b => gradAt m ι G a b p) i)
        (fun p => curlComp (fun a b => slopeAt m ι H a b 0 p) i)
        (fun p => curlComp (fun a b => slopeAt m ι H a b 2 p) i)
      + CellBox.angularWeight K ι.1 * K.tailNormSq Q (fun p => curlComp (fun a b => turnedSlopeAt m ι H a b p) i))

def LabelModeFactsStatement : Prop :=
  ∀ (K : CellBox), IsCellBox K → ∀ (m : ℕ) (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
    (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)), IsPeriodicSecondOrder v G H →
    ∀ (ι : ℤ × ℤ) (C : Fin 3 → Fin 3 → ℂ),
      let F : ℝ × ℝ → ℂ := fun p => ∑ a : Fin 3, ∑ b : Fin 3, C a b * gradAt m ι G a b p
      let Fc : Fin 3 → ℝ × ℝ → ℂ := fun c p => ∑ a : Fin 3, ∑ b : Fin 3, C a b * slopeAt m ι H a b c p
      AEStronglyMeasurable F (volume.restrict K.rect) ∧
      IntegrableOn (fun p => K.lineWeight p.1 * ‖F p‖ ^ 2) K.rect ∧
      (∀ c, AEStronglyMeasurable (Fc c) (volume.restrict K.rect) ∧
        IntegrableOn (fun p => p.1 * ‖Fc c p‖ ^ 2) K.rect) ∧
      (∀ ψ : ℝ × ℝ → ℂ, ContDiff ℝ 1 ψ → (∀ z, ψ (K.r₁, z) = 0) → (∀ z, ψ (K.r₂, z) = 0) →
        ∫ p in K.rect, (K.lineWeight p.1 : ℂ) * Fc 0 p * ψ p
          = -∫ p in K.rect, F p * CellBox.radialDeriv (fun p => (K.lineWeight p.1 : ℂ) * ψ p) p) ∧
      (∀ ψ : ℝ × ℝ → ℂ, ContDiff ℝ 1 ψ → (∀ r, ψ (r, K.z₁) = 0) → (∀ r, ψ (r, K.z₂) = 0) →
        ∫ p in K.rect, (K.lineWeight p.1 : ℂ) * Fc 2 p * ψ p
          = -∫ p in K.rect, (K.lineWeight p.1 : ℂ) * F p * CellBox.heightDeriv ψ p)

def LabelResolvedEnergyStatement : Prop :=
  ∀ (K : CellBox), IsCellBox K → ∀ (m : ℕ) (Q q : ℕ),
    ∀ (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
      (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)), IsPeriodicSecondOrder v G H →
      ∀ ι : ℤ × ℤ, (K.IsAxis → ι.1 = 0) →
        labelStrainEnergy K m ι Q q G H + labelStrainTail K m ι Q G H
            ≤ ∫ p in K.rect, p.1 * slopeSq m ι H p ∧
          labelVorticityEnergy K m ι Q q G H + labelVorticityTail K m ι Q G H
            ≤ ∫ p in K.rect, p.1 * curlSlopeSq m ι H p

def LeafNormsStatement : Prop :=
  ∀ (m : ℕ) (ι : ℤ × ℤ) (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
    (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (p : ℝ × ℝ), 0 < p.1 →
    cnormSq (labelVel m ι v p) = vecSq (velArray m ι v p) ∧
      cnormSq (labelGrad m ι G p) = sumSq (gradArray m ι G p) ∧
      cnormSq (curlOfGrad (labelGrad m ι G p)) = curlSq (gradArray m ι G p) ∧
      cnormSq (labelHess m ι H p) = slopeSq m ι H p ∧
      cnormSq (curlGradOfSecondDeriv (labelHess m ι H p)) = curlSlopeSq m ι H p

def LeafDensityLowerStatement : Prop :=
  ∀ (K : CellBox), IsCellBox K → ∀ (resolved : Finset (ℤ × ℤ)) (coef : ℤ × ℤ → ℝ × ℝ → ModeCoefficients)
    (ch : ModeCharges) (T : LeafValues), IsLeafValues K resolved coef ch T →
    ∀ ι ∈ resolved, ∀ p ∈ K.rect, ∀ (x2 xc : ℝ) (s : Fin 3 → Fin 3 → ℂ) (v : Fin 3 → ℂ),
      T.hessFloor ι * x2 ^ 2 + T.curlHessFloor ι * xc ^ 2 + sesqValue (T.localMatrix ι p) (pairVec s v)
          + T.boxPenalty ι s v
        ≤ (coef ι p).value x2 xc (Real.sqrt (sumSq s)) (Real.sqrt (curlSq s)) (Real.sqrt (vecSq v))

def rowPairing (K : CellBox) (f : ℝ × ℝ → Fin 3 → ℂ) (φ : Fin 3 → CellPoly) : ℂ :=
  ∫ p in K.rect, (p.1 : ℂ) * cdot (f p) (testValue K φ p)

structure RowProfile where
  vel : ℝ × ℝ → Fin 3 → ℂ
  grad : ℝ × ℝ → Fin 3 → Fin 3 → ℂ
  lap : ℝ × ℝ → Fin 3 → ℂ
  presGrad : ℝ × ℝ → Fin 3 → ℂ
  radialSide : Fin 2 → ℝ → Fin 3 → ℂ
  heightSide : Fin 2 → ℝ → Fin 3 → ℂ
  radialPres : Fin 2 → ℝ → ℂ
  heightPres : Fin 2 → ℝ → ℂ

def sideRadius (K : CellBox) (e : Fin 2) : ℝ := if e = 0 then K.r₁ else K.r₂

def sideHeight (K : CellBox) (e : Fin 2) : ℝ := if e = 0 then K.z₁ else K.z₂

def sideSign (e : Fin 2) : ℂ := if e = 0 then -1 else 1

def rowBoundaryGrad (K : CellBox) (R : RowProfile) (φ : Fin 3 → CellPoly) : ℂ :=
  ∑ e : Fin 2, sideSign e *
    ((∫ z in Set.Icc K.z₁ K.z₂, (sideRadius K e : ℂ) * cdot (R.radialSide e z) (testValue K φ (sideRadius K e, z)))
      + ∫ r in Set.Icc K.r₁ K.r₂, (r : ℂ) * cdot (R.heightSide e r) (testValue K φ (r, sideHeight K e)))

def rowBoundaryPres (K : CellBox) (R : RowProfile) (φ : Fin 3 → CellPoly) : ℂ :=
  ∑ e : Fin 2, sideSign e *
    ((∫ z in Set.Icc K.z₁ K.z₂, (sideRadius K e : ℂ) * R.radialPres e z
        * (starRingEnd ℂ) ((φ 0).eval K (sideRadius K e, z)))
      + ∫ r in Set.Icc K.r₁ K.r₂, (r : ℂ) * R.heightPres e r * (starRingEnd ℂ) ((φ 2).eval K (r, sideHeight K e)))

def rowVolume (K : CellBox) (k freq : ℝ) (R : RowProfile) (φ : Fin 3 → CellPoly) : ℂ :=
  ∫ p in K.rect, (p.1 : ℂ) *
    ((∑ a : Fin 3, ∑ b : Fin 3, R.grad p a b * (starRingEnd ℂ) (testGrad K k φ p a b))
      + cdot (fun a => ((freq : ℂ) * Complex.I + 1 / 2) * R.vel p a
          + (1 / 2 : ℂ) * ((p.1 : ℂ) * R.grad p a 0 + (p.2 : ℂ) * R.grad p a 2)) (testValue K φ p))

structure IsRowProfile (K : CellBox) (k : ℝ) (R : RowProfile) : Prop where
  measurable : AEStronglyMeasurable R.vel (volume.restrict K.rect) ∧ AEStronglyMeasurable R.grad (volume.restrict K.rect) ∧
    AEStronglyMeasurable R.lap (volume.restrict K.rect) ∧ AEStronglyMeasurable R.presGrad (volume.restrict K.rect)
  integrable : IntegrableOn (fun p => p.1 * (cnormSq (R.vel p) + ∑ a : Fin 3, cnormSq (R.grad p a)
    + cnormSq (R.lap p) + cnormSq (R.presGrad p))) K.rect
  laplacian_parts : ∀ φ : Fin 3 → CellPoly, IsAxisRegularTest K k φ →
    rowPairing K R.lap φ
      = rowBoundaryGrad K R φ - ∫ p in K.rect, (p.1 : ℂ) * ∑ a : Fin 3, ∑ b : Fin 3,
          R.grad p a b * (starRingEnd ℂ) (testGrad K k φ p a b)
  pressure_parts : ∀ φ : Fin 3 → CellPoly, IsTestSolenoidal K k φ → IsAxisRegularTest K k φ →
    rowPairing K R.presGrad φ = rowBoundaryPres K R φ

def CellRowFormulaStatement : Prop :=
  ∀ (K : CellBox), IsCellBox K → ∀ (k freq : ℝ) (R : RowProfile), IsRowProfile K k R →
    ∀ (couple drive f : ℝ × ℝ → Fin 3 → ℂ),
      AEStronglyMeasurable couple (volume.restrict K.rect) → AEStronglyMeasurable drive (volume.restrict K.rect) →
      IntegrableOn (fun p => p.1 * (cnormSq (couple p) + cnormSq (drive p))) K.rect →
      (∀ p ∈ K.rect, f p = fun a => ((freq : ℂ) * Complex.I + 1 / 2) * R.vel p a
          + (1 / 2 : ℂ) * ((p.1 : ℂ) * R.grad p a 0 + (p.2 : ℂ) * R.grad p a 2)
          - R.lap p a + couple p a + drive p a + R.presGrad p a) →
      ∀ φ : Fin 3 → CellPoly, IsTestSolenoidal K k φ → IsAxisRegularTest K k φ →
        rowPairing K f φ = rowVolume K k freq R φ - rowBoundaryGrad K R φ + rowBoundaryPres K R φ
          + rowPairing K couple φ + rowPairing K drive φ

def crossVec (u w : Space) : Space :=
  ∑ i : Fin 3, (∑ j : Fin 3, ∑ l : Fin 3, alternatingSymbol i j l * u j * w l) • unitVector i

def couplingField (W : ℝ → Space → Space) (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space)) :
    ℝ → Space → Space :=
  fun σ y => crossVec (curlVec (G σ y)) (W σ y) + crossVec (vorticityOf W σ y) (v σ y)

def RowLowPartStatement : Prop :=
  ∀ (m : ℕ) (K : CellBox) (B : CellBases) (L : CellLayout), IsHarmonicLayout m K B L.modes L →
    ∀ (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
      (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (Pg : ℝ → Space → Space),
      IsPeriodicSecondOrder v G H → IsPeriodicPressure Pg →
      ∀ (ι : ℤ × ℤ), L.modes = {ι.1} → (K.IsAxis → ι.1 = 0) → ∀ (P : ℝ) (R : RowProfile),
        IsRowProfile K (labelAzimuth m ι : ℝ) R →
        (∀ᵐ p ∂(volume.restrict K.rect), R.vel p = velArray m ι v p ∧ R.grad p = gradArray m ι G p ∧
          R.lap p = (fun a => ∑ c : Fin 3, slopeAt m ι H a c c p) ∧ R.presGrad p = velArray m ι Pg p) →
        ∀ φ : Fin 3 → CellPoly, IsTestSolenoidal K (labelAzimuth m ι : ℝ) φ →
          IsAxisRegularTest K (labelAzimuth m ι : ℝ) φ →
          IsTestOfShape K L.degSide φ → L.degSide + 2 ≤ L.degCoef → IsPressureSegmentation L →
          rowVolume K (labelAzimuth m ι : ℝ) (labelTimeFreq P ι) R φ - rowBoundaryGrad K R φ
              + rowBoundaryPres K R φ
            = ∑ d, ownRowVector L (labelAzimuth m ι : ℝ) (labelTimeFreq P ι) φ d
                * harmonicData L (labelTime ι) v G H Pg d

def lowCoupling (K : CellBox) (Q : ℕ) (Wα Ωα : ℝ × ℝ → Fin 3 → ℂ) (s : Fin 3 → Fin 3 → ℝ × ℝ → ℂ)
    (u : Fin 3 → ℝ × ℝ → ℂ) (p : ℝ × ℝ) : Fin 3 → ℂ :=
  fun i => ∑ j : Fin 3, ∑ l : Fin 3, (alternatingSymbol i j l : ℂ) *
      (curlComp (fun a b => K.proj Q Q (s a b) p) j * Wα p l + Ωα p j * K.proj (Q - 1) (Q - 1) (u l) p)

/-- The property that `F` is a strong right side with the pressure term `Pg`: almost everywhere
`F = g − tr H + couplingField W v G + Σ κᵢ bᵢ + Pg`. Here `couplingField W v G` is
`ω × W + (curl W) × v`, with `ω` the curl read off the gradient `G` of `v`. -/
def IsStrongRightSide {k : ℕ} (W : ℝ → Space → Space) (b : Fin k → ℝ → Space → Space) (κ : Fin k → ℝ)
    (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
    (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (g F Pg : ℝ → Space → Space) : Prop :=
  ∀ᵐ z : ℝ × Space, F z.1 z.2 = g z.1 z.2 - secondDerivTrace (H z.1 z.2) + couplingField W v G z.1 z.2
    + ∑ i, κ i • b i z.1 z.2 + Pg z.1 z.2

def LowSlotFormValueStatement : Prop :=
  ∀ (L : CellLayout) (A : ℝ × ℝ → Matrix (Fin 12) (Fin 12) ℂ) (u : L.Datum → ℂ),
    (∀ i j, Measurable (fun p => A p i j)) → (∃ C : ℝ, ∀ p ∈ L.box.rect, ∀ i j, ‖A p i j‖ ≤ C) →
    IsCellBox L.box →
    quadFormValue (lowSlotForm L A) u
      = ∑ n : L.modes, (∫ p in L.box.rect, ((L.box.lineWeight p.1 * CellScalars.rHat L.box p : ℝ) : ℂ) *
          matrixSesq (A p) (pairVec (lowStrainOf L u n · · p) (lowVelocityOf L u n · p))
            (pairVec (lowStrainOf L u n · · p) (lowVelocityOf L u n · p))).re

def cellState {k n : ℕ} (M : CellMesh) (K : Fin M.count) (A : CellModeLayouts) (v : ℝ → Space → Space)
    (G : ℝ → Space → (Space →L[ℝ] Space)) (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space))
    (Pg : ℝ → Space → Space) (κ ζ : Fin k → ℝ) (η : Fin n → ℂ) : CellIndex M K A n k → ℂ :=
  Sum.elim (Sum.elim (fun x => modeData A x.1.1 v G H Pg x.2) η)
    (Sum.elim (fun i => ((κ i : ℝ) : ℂ)) (fun i => ((ζ i : ℝ) : ℂ)))

section CellForm

variable {k : ℕ} {C : Type} {nE nM : ℕ}

def cellPos (D : CellLayerData k C nE nM) (K : Fin D.mesh.count) (q : Fin k → ℝ) (v : ℝ → Space → Space)
    (G : ℝ → Space → (Space →L[ℝ] Space)) (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) : ENNReal :=
  (∑' ι : ℤ × ℤ, ∫⁻ p in (D.mesh.box K).rect, ENNReal.ofReal (D.labelDensity q v G H ι p * p.1))
    + ∫⁻ p in (D.mesh.box K).rect, D.stretchPosMean v G p * ENNReal.ofReal p.1

def cellNeg (D : CellLayerData k C nE nM) (K : Fin D.mesh.count) (q : Fin k → ℝ) (v : ℝ → Space → Space)
    (G : ℝ → Space → (Space →L[ℝ] Space)) (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) : ENNReal :=
  (∑' ι : ℤ × ℤ, ∫⁻ p in (D.mesh.box K).rect, ENNReal.ofReal (-(D.labelDensity q v G H ι p * p.1)))
    + ∫⁻ p in (D.mesh.box K).rect, D.stretchNegMean v G p * ENNReal.ofReal p.1

open Classical in
def offPos (D : CellLayerData k C nE nM) (K : Fin D.mesh.count) (q : Fin k → ℝ) (mc : ModeCharges)
    (ec : ℤ × ℤ → TailBand.EntryCharges) (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
    (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) : ENNReal :=
  ∑' ι : ℤ × ℤ, if ι ∈ D.mesh.resolved K then 0 else ∫⁻ p in (D.mesh.box K).rect,
    ENNReal.ofReal (TailBand.offModeDensity (D.pieces q) (D.cert.period q) (D.bounds q) D.cert.weightFn mc (ec ι)
      D.azimuthOrder ι v G H p * p.1)

open Classical in
def offNeg (D : CellLayerData k C nE nM) (K : Fin D.mesh.count) (q : Fin k → ℝ) (mc : ModeCharges)
    (ec : ℤ × ℤ → TailBand.EntryCharges) (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
    (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) : ENNReal :=
  ∑' ι : ℤ × ℤ, if ι ∈ D.mesh.resolved K then 0 else ∫⁻ p in (D.mesh.box K).rect,
    ENNReal.ofReal (-(TailBand.offModeDensity (D.pieces q) (D.cert.period q) (D.bounds q) D.cert.weightFn mc (ec ι)
      D.azimuthOrder ι v G H p * p.1))

def rowShare (D : CellLayerData k C nE nM) (K : Fin D.mesh.count) (F : ℝ → Space → Space) : ℝ :=
  ∑ ι ∈ D.mesh.tested K, D.rows.testWeight K ι *
    Coupling.inverseWeightedSq (D.rows.testBlockMatrix D.mesh.box K ι) (D.rows.cellMoment D.mesh.box D.azimuthOrder K ι F)

def pairWeight (κ ζ : Fin k → ℝ) : Fin k ⊕ Fin k → ℝ
  | .inl i => κ i
  | .inr i => 2 * ζ i

def pairShare (D : CellLayerData k C nE nM) (K : Fin D.mesh.count) (labels : Finset (ℤ × ℤ))
    (X : Fin k ⊕ Fin k → ℤ × ℤ → ℝ × ℝ → Fin 3 → Fin 3 → ℂ) (κ ζ : Fin k → ℝ)
    (G : ℝ → Space → (Space →L[ℝ] Space)) : ℝ :=
  ∑ g : Fin k ⊕ Fin k, pairWeight κ ζ g * ∑ ι ∈ labels,
    (∫ p in (D.mesh.box K).rect, (p.1 : ℂ) * ∑ a : Fin 3, ∑ b : Fin 3,
      gradAt D.azimuthOrder ι G a b p * (starRingEnd ℂ) (X g ι p a b)).re

def pairStrainSlack (D : CellLayerData k C nE nM) (K : Fin D.mesh.count) (S : Finset (ℤ × ℤ)) (w : ℤ × ℤ → ℝ)
    (G : ℝ → Space → (Space →L[ℝ] Space)) : ℝ :=
  ∑ ι ∈ S, w ι * ∫ p in (D.mesh.box K).rect, p.1 * ∑ a : Fin 3, ∑ b : Fin 3, ‖gradAt D.azimuthOrder ι G a b p‖ ^ 2

def IsCellFormBound (D : CellLayerData k C nE nM) (K : Fin D.mesh.count) (A : CellModeLayouts) {n : ℕ}
    (Ψ : Matrix (CellIndex D.mesh K A n k) (CellIndex D.mesh K A n k) ℂ)
    (mc : ModeCharges) (ec : ℤ × ℤ → TailBand.EntryCharges) (labels : Finset (ℤ × ℤ))
    (X : Fin k ⊕ Fin k → ℤ × ℤ → ℝ × ℝ → Fin 3 → Fin 3 → ℂ)
    (slackLabels : Finset (ℤ × ℤ)) (slackWeight : ℤ × ℤ → ℝ) (kappaCost : ℝ) (cr : (ℝ → Space → Space) → ℝ) : Prop :=
  ∀ q ∈ D.cert.params, ∀ v G H g, IsPerturbation D.cert.symmetries (D.cert.period q) v G H g →
    ∀ (κ : Fin k → ℝ) (F Pg : ℝ → Space → Space), AEStronglyMeasurable (fun z : ℝ × Space => F z.1 z.2) volume →
      IsTimePeriodic F → periodLIntegral (fun σ y => ‖F σ y‖ ^ 2) < ⊤ → IsPeriodicPressure Pg →
      (∀ᵐ z : ℝ × Space, Pg z.1 (flipPoint z.2) = flipPoint (Pg z.1 z.2)) →
      IsStrongRightSide D.given D.cert.actuator κ v G H g F Pg → ∀ ζ : Fin k → ℝ, ∀ η : Fin n → ℂ,
        ENNReal.ofReal (quadFormValue Ψ (cellState D.mesh K A v G H Pg κ ζ η))
            + ENNReal.ofReal (-(rowShare D K F + pairShare D K labels X κ ζ G))
            + ENNReal.ofReal (pairStrainSlack D K slackLabels slackWeight G) + ENNReal.ofReal (cr v)
            + cellNeg D K q v G H + offPos D K q mc ec v G H
          ≤ cellPos D K q v G H + offNeg D K q mc ec v G H
            + ENNReal.ofReal (rowShare D K F + pairShare D K labels X κ ζ G)
            + ENNReal.ofReal (-quadFormValue Ψ (cellState D.mesh K A v G H Pg κ ζ η))
            + ENNReal.ofReal (kappaCost * ∑ i, κ i ^ 2)

end CellForm

section Entry

variable {k : ℕ} {C : Type} {nE nM : ℕ}

def creditShare (D : CellLayerData k C nE nM) (R : CellCalculusEntry D) (K : Fin D.mesh.count)
    (v : ℝ → Space → Space) : ℝ :=
  ∑ j, ∫ p in (R.creditPatch j).region ∩ (D.mesh.box K).rect,
    (R.creditPatch j).charge p * (cnormSq (modeVel (flipLabel (R.creditPatch j).label) v 0 (planePoint p))
      + cnormSq (modeVel (-(flipLabel (R.creditPatch j).label)) v 0 (planePoint p))) * p.1

def CellFormBoundsHold (D : CellLayerData k C nE nM) (R : CellCalculusEntry D) : Prop :=
  ∀ K : Fin D.mesh.count, IsCellFormBound D K (R.layouts K) (R.cellForm K) (D.charges (some K))
    (R.entryCharges K) R.pairLabels (R.pairProfile K) (R.pairSlackLabels K) (R.pairSlackWeight K) (R.kappaCost K)
    (creditShare D R K)

end Entry

section Assembly

variable {k : ℕ} {C : Type} {nE nM : ℕ}

def energyBudget (D : CellLayerData k C nE nM) (R : CellCalculusEntry D) (K : Fin D.mesh.count)
    (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
    (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (Pg : ℝ → Space → Space) : ℝ :=
  ∑ ι ∈ D.mesh.resolved K,
    ((R.leaves K).hessFloor ι * ((∫ p in (D.mesh.box K).rect, p.1 * slopeSq D.azimuthOrder ι H p)
        - labelStrainTail (D.mesh.box K) D.azimuthOrder ι ((R.layouts K).layout ι).degCoef G H)
      + (R.leaves K).curlHessFloor ι * ((∫ p in (D.mesh.box K).rect, p.1 * curlSlopeSq D.azimuthOrder ι H p)
        - labelVorticityTail (D.mesh.box K) D.azimuthOrder ι ((R.layouts K).layout ι).degCoef G H)
      + ∑ n : ((R.layouts K).layout ι).modes,
          (∫ p in (D.mesh.box K).rect, (p.1 : ℂ) *
            matrixSesq ((R.leaves K).localMatrix ι p)
              (pairVec (lowStrainOf ((R.layouts K).layout ι) (modeData (R.layouts K) ι v G H Pg) n · · p)
                (lowVelocityOf ((R.layouts K).layout ι) (modeData (R.layouts K) ι v G H Pg) n · p))
              (pairVec (lowStrainOf ((R.layouts K).layout ι) (modeData (R.layouts K) ι v G H Pg) n · · p)
                (lowVelocityOf ((R.layouts K).layout ι) (modeData (R.layouts K) ι v G H Pg) n · p))).re)

def tailCredit (D : CellLayerData k C nE nM) (R : CellCalculusEntry D) (K : Fin D.mesh.count)
    (G : ℝ → Space → (Space →L[ℝ] Space)) (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) : ℝ :=
  ∑ ι ∈ D.mesh.resolved K,
    ((R.leaves K).hessFloor ι * labelStrainTail (D.mesh.box K) D.azimuthOrder ι ((R.layouts K).layout ι).degCoef G H
      + (R.leaves K).curlHessFloor ι
        * labelVorticityTail (D.mesh.box K) D.azimuthOrder ι ((R.layouts K).layout ι).degCoef G H)

def EnergyLeafBoundStatement : Prop :=
  ∀ {k : ℕ} {C : Type} {nE nM : ℕ} (D : CellLayerData k C nE nM) (R : CellCalculusEntry D),
    CellCalculusConditions D R → ∀ K : Fin D.mesh.count, ∀ q ∈ D.cert.params,
    ∀ v G H g, IsPerturbation D.cert.symmetries (D.cert.period q) v G H g →
    ∀ (Pg : ℝ → Space → Space), IsPeriodicPressure Pg → ∀ κ ζ : Fin k → ℝ, ∀ η : Fin (R.portCount K) → ℂ,
      quadFormValue (energyLeafForm D R K) (cellState D.mesh K (R.layouts K) v G H Pg κ ζ η)
        ≤ energyBudget D R K v G H Pg

def IsResidualFormBound (D : CellLayerData k C nE nM) (R : CellCalculusEntry D) (K : Fin D.mesh.count)
    (Ψ : Matrix (CellIndex D.mesh K (R.layouts K) (R.portCount K) k)
      (CellIndex D.mesh K (R.layouts K) (R.portCount K) k) ℂ) : Prop :=
  ∀ q ∈ D.cert.params, ∀ v G H g, IsPerturbation D.cert.symmetries (D.cert.period q) v G H g →
    ∀ (κ : Fin k → ℝ) (F Pg : ℝ → Space → Space), AEStronglyMeasurable (fun z : ℝ × Space => F z.1 z.2) volume →
      IsTimePeriodic F → periodLIntegral (fun σ y => ‖F σ y‖ ^ 2) < ⊤ → IsPeriodicPressure Pg →
      (∀ᵐ z : ℝ × Space, Pg z.1 (flipPoint z.2) = flipPoint (Pg z.1 z.2)) →
      IsStrongRightSide D.given D.cert.actuator κ v G H g F Pg → ∀ ζ : Fin k → ℝ, ∀ η : Fin (R.portCount K) → ℂ,
        ENNReal.ofReal (quadFormValue Ψ (cellState D.mesh K (R.layouts K) v G H Pg κ ζ η)
              + energyBudget D R K v G H Pg)
            + ENNReal.ofReal (-(rowShare D K F + pairShare D K R.pairLabels (R.pairProfile K) κ ζ G))
            + ENNReal.ofReal (pairStrainSlack D K (R.pairSlackLabels K) (R.pairSlackWeight K) G)
            + ENNReal.ofReal (creditShare D R K v)
            + cellNeg D K q v G H + offPos D K q (D.charges (some K)) (R.entryCharges K) v G H
          ≤ cellPos D K q v G H + offNeg D K q (D.charges (some K)) (R.entryCharges K) v G H
            + ENNReal.ofReal (rowShare D K F + pairShare D K R.pairLabels (R.pairProfile K) κ ζ G)
            + ENNReal.ofReal (-(quadFormValue Ψ (cellState D.mesh K (R.layouts K) v G H Pg κ ζ η)
              + energyBudget D R K v G H Pg))
            + ENNReal.ofReal (R.kappaCost K * ∑ i, κ i ^ 2)

def CellFormAssemblyStatement : Prop :=
  ∀ {k : ℕ} {C : Type} {nE nM : ℕ} (D : CellLayerData k C nE nM) (R : CellCalculusEntry D),
    CellCalculusConditions D R → (∀ K, IsResidualFormBound D R K (R.cellForm K - energyLeafForm D R K)) →
      CellFormBoundsHold D R

/-- If `EnergyLeafBoundStatement` holds, then `CellFormAssemblyStatement` holds. The first bounds
the form `energyLeafForm D R K` at the cell state of a perturbation by
`energyBudget D R K v G H Pg`. The second says that, under `CellCalculusConditions`, the bounds
`IsResidualFormBound` of `R.cellForm K - energyLeafForm D R K` for all cells `K` give
`CellFormBoundsHold D R`. -/
theorem cellFormAssembly_of (h : EnergyLeafBoundStatement) : CellFormAssemblyStatement := by
  intro k C nE nM D R hR hres K q hq v G H g hpert κ F Pg hFm hFper hFL2 hPg hflip hF ζ η
  have hE := h D R hR K q hq v G H g hpert Pg hPg κ ζ η
  have hB := hres K q hq v G H g hpert κ F Pg hFm hFper hFL2 hPg hflip hF ζ η
  have hsub : ∀ {X : Type} [Fintype X] (A B : Matrix X X ℂ) (u : X → ℂ),
      quadFormValue (A - B) u = quadFormValue A u - quadFormValue B u := by
    intro X _ A B u
    unfold quadFormValue
    rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re]
  rw [hsub] at hB
  have hle : quadFormValue (R.cellForm K) (cellState D.mesh K (R.layouts K) v G H Pg κ ζ η)
      ≤ quadFormValue (R.cellForm K) (cellState D.mesh K (R.layouts K) v G H Pg κ ζ η)
          - quadFormValue (energyLeafForm D R K) (cellState D.mesh K (R.layouts K) v G H Pg κ ζ η)
          + energyBudget D R K v G H Pg := by linarith
  have h1 := ENNReal.ofReal_le_ofReal hle
  have h2 := ENNReal.ofReal_le_ofReal (neg_le_neg hle)
  exact (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add h1 le_rfl) le_rfl) le_rfl) le_rfl) le_rfl).trans
    (hB.trans (add_le_add (add_le_add le_rfl h2) le_rfl))

end Assembly

end CellCalculus

end CertCell

end Breakdown

/-! ### Lemmas shared by several modules -/

namespace Breakdown.CertCell.CellCalculus

open MeasureTheory in
/-- The sine coefficient of frequency zero vanishes: `harmonicSin 0 f = 0` for every
`f : ℝ → ℝ³ → β` with values in a real normed space `β`. -/
theorem harmonicSin_at_zero {β : Type*} [NormedAddCommGroup β] [NormedSpace ℝ β] (f : ℝ → Space → β) :
    harmonicSin 0 f = 0 := by
  funext y
  simp [harmonicSin]

section

open MeasureTheory ComplexConjugate

/-- The cosine coefficient `harmonicCos ν f y = ∫ τ in [0, 1], cos (2 * π * ν * τ) • f τ y` is even
in the frequency: `harmonicCos (-ν) f = harmonicCos ν f` for every integer `ν`. -/
theorem harmonicCos_negFreq (ν : ℤ) {β : Type*} [NormedAddCommGroup β] [NormedSpace ℝ β] (f : ℝ → Space → β) :
    harmonicCos (-ν) f = harmonicCos ν f := by
  funext y
  simp only [harmonicCos, Int.cast_neg, mul_neg, neg_mul, Real.cos_neg]

/-- The sine coefficient `harmonicSin ν f y = -∫ τ in [0, 1], sin (2 * π * ν * τ) • f τ y` is odd
in the frequency: `harmonicSin (-ν) f = -harmonicSin ν f` for every integer `ν`. -/
theorem harmonicSin_negFreq (ν : ℤ) {β : Type*} [NormedAddCommGroup β] [NormedSpace ℝ β] (f : ℝ → Space → β) :
    harmonicSin (-ν) f = -harmonicSin ν f := by
  funext y
  simp only [harmonicSin, Pi.neg_apply, Int.cast_neg, mul_neg, neg_mul, Real.sin_neg, neg_smul, integral_neg]

end

open MeasureTheory Set Filter in
/-- For every label `ι : ℤ × ℤ`, `harmonicMode (labelTime ι) ι.1 = ι`, where
`labelTime ι = 2 * ι.2 - ι.1` and `harmonicMode ν n = (n, (n + ν) / 2)`. -/
theorem harmonicMode_label (ι : ℤ × ℤ) : harmonicMode (labelTime ι) ι.1 = ι := by
  refine Prod.ext rfl ?_
  simp only [harmonicMode, labelTime]
  omega

open MeasureTheory in
/-- The tuple of the sine coefficients of frequency zero is zero:
`sinTuple 0 v G H Pg = (0, 0, 0, 0, 0)`. -/
theorem sinTuple_at_zero (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
    (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (Pg : ℝ → Space → Space) :
    sinTuple 0 v G H Pg = ((0, 0, 0, 0, 0) : CellCert.Assembly.FieldTuple 0) := by
  simp only [sinTuple, harmonicSin_at_zero]

section

open MeasureTheory ComplexConjugate

/-- The tuple `cosTuple ν v G H Pg` of the cosine coefficients of `v`, `G`, `H` and `Pg` is even in
the frequency: `cosTuple (-ν) v G H Pg = cosTuple ν v G H Pg`. -/
theorem cosTuple_negFreq (ν : ℤ) (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
    (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (Pg : ℝ → Space → Space) :
    cosTuple (-ν) v G H Pg = cosTuple ν v G H Pg := by
  simp only [cosTuple, harmonicCos_negFreq]

/-- The tuple `sinTuple ν v G H Pg` of the sine coefficients of `v`, `G`, `H` and `Pg` is odd in
the frequency: `sinTuple (-ν) v G H Pg = -sinTuple ν v G H Pg`. -/
theorem sinTuple_negFreq (ν : ℤ) (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
    (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (Pg : ℝ → Space → Space) :
    sinTuple (-ν) v G H Pg = -sinTuple ν v G H Pg := by
  simp only [sinTuple, harmonicSin_negFreq, Prod.neg_mk, neg_zero]

end

end Breakdown.CertCell.CellCalculus
