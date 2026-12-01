/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.Defs
public import NavierStokes.Unforced.FracCert.StFree
public import PDE.Analysis.Complex.Definitions

/-!
# Statements for the step from a cell certificate to a steady certificate

## Motivation

A cell certificate `IsFracCell α c` gives a steady certificate for the data `c.toCertData α`.
Six clauses of the steady certificate are not clauses of the cell certificate and need proofs:
the regularity and the lower bound of the model, the comparison of the model form, of the
model field and of the model pins with the true ones, and the bound of the split rows. This
module states them, with the auxiliary identities, as propositions. It serves the analogue
with fractional dissipation, in the step from a cell certificate to a steady certificate
(question `unforced`); the cell layer of the unforced equations reaches it too.

## The idea

The data `c.toCertData α` take the model form, the model field and the model pins of the cell
data, evaluated at a chosen gradient and second derivative of the field `v`. The statements
`ModelRegularStatement`, `ModelLowerStatement`, `ModelFormStatement`, `ModelFieldStatement`,
`ModelPinStatement` and `SplitRowsStatement` are the clauses `model_regular`, `model_lower`,
`model_form`, `model_field`, `model_pin` and `split_rows` of `IsFracCert` for these data, each
with the hypotheses `1 < α < 5/4` and `IsFracCell α c`. The other statements are tools: the
chosen derivatives agree almost everywhere with any pair of derivatives; a gradient field can
be replaced by one of the symmetry class without changing the row norm; three integral
identities for second derivatives and curls; an algebraic identity for the convection term;
and the lower bound of the smoothing form on the Fourier side.

## Main results

The module has only definitions.

* **definition** `Breakdown.CellCert.ModelRegularStatement`,
  `Breakdown.CellCert.ModelLowerStatement`: the model field is measurable and locally square
  integrable; and
  `coercivity · size² ≤ modelForm + rows(modelField + Q)² + pinWeight · ∑ modelPinᵢ²` for every
  gradient field `Q`.
* **definition** `Breakdown.CellCert.ModelFormStatement`,
  `Breakdown.CellCert.ModelFieldStatement`, `Breakdown.CellCert.ModelPinStatement`: the model
  form is at most the pairing of the local field with `-Δv` plus `potLoss · size²`; the local
  field and the model field differ, up to a gradient field, by at most `rowLoss · size` in the
  row norm; the model pins and the pins differ by at most `pinLoss · size`.
* **definition** `Breakdown.CellCert.SplitRowsStatement`: the row norm of the split field is
  at most `splitBound` times the split energy.
* **definition** `Breakdown.CellCert.SmoothingLowerStatement`: for `λ > 0` and `φ` in `L²`,
  `∫ (x/(λ + x)) |φ̂|² ≤ smoothingForm λ φ` with `x = (2π|ξ|)²`.
* **definition** `Breakdown.CellCert.ChosenAgreeStatement`,
  `Breakdown.CellCert.ClassAverageRowsStatement`: for a field of second order `(v, G, H)`, the
  chosen derivatives `chosenGrad m v` and `chosenSecond m v` agree almost everywhere with `G`
  and `H`; for a cell certificate, a measurable `F` with `|F|²` locally integrable and a
  gradient field `Q`, there is a gradient field `Q'` of the symmetry class such that `F + Q'`
  and `F + Q` have the same row norm.
* **definition** `Breakdown.CellCert.SecondIdentityStatement`,
  `Breakdown.CellCert.CrossIdentityStatement`: for a field of second order,
  `∫ |D²v|² = ∫ |Δv|²`, `∫ |∇ curl v|² = ∫ |Δv|²` and `∫ |curl v|² = ∫ |∇v|²`; and
  `Dw u + Du w = (curl Dw) × u + (curl Du) × w + (Du)ᵀ w + (Dw)ᵀ u` for vectors `u`, `w` and
  linear maps `Du`, `Dw`.

The six clause statements are for every field of second order `(v, G, H)` of the order of the
data, and the first five for every parameter `p` in the box of the data. The three
comparisons and the bound of the split rows assume a weak fractional power `P` of `v`; the
three comparisons also assume that the drift field of `v` is in `L²`.

## Relations

The module builds on `NavierStokes.Unforced.FracCell.Defs` and
`NavierStokes.Unforced.FracCert.StFree`. Each statement is treated in the module of the same
name without `Statement`, for example `NavierStokes.Unforced.FracCell.ModelLower` and
`NavierStokes.Unforced.FracCell.SplitRows`: the tools are proved there, the six clauses are
derived there from the tools and from further statements.
`NavierStokes.Unforced.FracCell.Assembly` derives `IsFracCert` from the six clause statements,
and `NavierStokes.Unforced.FracCell.CertificateOfCell` closes them in
`Breakdown.CellCert.isFracCert_of_cell`.

## What stays open

The module states the propositions and proves none. The clause statements have a cell
certificate as hypothesis; no cell certificate is constructed in the library.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory Matrix

noncomputable section

namespace Breakdown

namespace CellCert

open SteadyCert

def ChosenAgreeStatement : Prop :=
  ∀ (m : ℕ) (v : Space → Space) (G : Space → (Space →L[ℝ] Space)) (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)),
    IsSecondOrderField m v G H → FracCellData.chosenGrad m v =ᵐ[volume] G ∧ FracCellData.chosenSecond m v =ᵐ[volume] H

def ClassAverageRowsStatement : Prop :=
  ∀ (α : ℝ) {k N : ℕ} (c : FracCellData k N), IsFracCell α c →
    ∀ F : Space → Space, AEStronglyMeasurable F volume → IsLocalSquareIntegrable (fun y => ‖F y‖ ^ 2) →
    ∀ Q : Space → Space, IsGradientField Q →
      ∃ Q' : Space → Space, IsGradientField Q' ∧ IsClassField c.order Q' ∧
        c.toFracCertData.rows (fun y => F y + Q' y) = c.toFracCertData.rows (fun y => F y + Q y)

def SecondIdentityStatement : Prop :=
  ∀ (m : ℕ) (v : Space → Space) (G : Space → (Space →L[ℝ] Space)) (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)),
    IsSecondOrderField m v G H →
      (∫ y, fullSecondSq (H y)) = (∫ y, ‖secondTrace (H y)‖ ^ 2) ∧
      (∫ y, curlGradSq (H y)) = (∫ y, ‖secondTrace (H y)‖ ^ 2) ∧
      (∫ y, ‖curlOf (G y)‖ ^ 2) = (∫ y, entrySq (G y))

def CrossIdentityStatement : Prop :=
  ∀ (u w : Space) (Du Dw : Space →L[ℝ] Space),
    Dw u + Du w = crossVec (curlOf Dw) u + crossVec (curlOf Du) w
      + ContinuousLinearMap.adjoint Du w + ContinuousLinearMap.adjoint Dw u

def ModelRegularStatement : Prop :=
  ∀ (α : ℝ), 1 < α → α < 5 / 4 → ∀ {k N : ℕ} (c : FracCellData k N), IsFracCell α c →
    ∀ p ∈ box (c.toCertData α).radius, ∀ v G H, IsSecondOrderField (c.toCertData α).order v G H →
      ∀ κ : Fin k → ℝ, AEStronglyMeasurable ((c.toCertData α).modelField p v κ) volume ∧
        IsLocalSquareIntegrable (fun y => ‖(c.toCertData α).modelField p v κ y‖ ^ 2)

def ModelLowerStatement : Prop :=
  ∀ (α : ℝ), 1 < α → α < 5 / 4 → ∀ {k N : ℕ} (c : FracCellData k N), IsFracCell α c →
    ∀ p ∈ box (c.toCertData α).radius, ∀ v G H, IsSecondOrderField (c.toCertData α).order v G H →
      ∀ κ : Fin k → ℝ, ∀ Q, IsGradientField Q →
        (c.toCertData α).coercivity * (c.toCertData α).size G H κ ^ 2 ≤ (c.toCertData α).modelForm p v κ
          + (c.toCertData α).rows (fun y => (c.toCertData α).modelField p v κ y + Q y) ^ 2
          + (c.toCertData α).pinWeight * ∑ i, (c.toCertData α).modelPin p v i ^ 2

def ModelFormStatement : Prop :=
  ∀ (α : ℝ), 1 < α → α < 5 / 4 → ∀ {k N : ℕ} (c : FracCellData k N), IsFracCell α c →
    ∀ p ∈ box (c.toCertData α).radius, ∀ v G H, IsSecondOrderField (c.toCertData α).order v G H → ∀ P,
      IsWeakFractionalPower α v P → MemLp (driftField α ((c.toCertData α).rotationRate p) v G) 2 volume →
      ∀ κ : Fin k → ℝ, (c.toCertData α).modelForm p v κ - (c.toCertData α).potLoss * (c.toCertData α).size G H κ ^ 2
        ≤ l2Pair ((c.toCertData α).localField α p v G H κ) (negSecondTrace H)

def ModelFieldStatement : Prop :=
  ∀ (α : ℝ), 1 < α → α < 5 / 4 → ∀ {k N : ℕ} (c : FracCellData k N), IsFracCell α c →
    ∀ p ∈ box (c.toCertData α).radius, ∀ v G H, IsSecondOrderField (c.toCertData α).order v G H → ∀ P,
      IsWeakFractionalPower α v P → MemLp (driftField α ((c.toCertData α).rotationRate p) v G) 2 volume →
      ∀ κ : Fin k → ℝ, ∃ Q, IsGradientField Q ∧
        (c.toCertData α).rows (fun y => (c.toCertData α).localField α p v G H κ y
          - (c.toCertData α).modelField p v κ y + Q y) ≤ (c.toCertData α).rowLoss * (c.toCertData α).size G H κ

def ModelPinStatement : Prop :=
  ∀ (α : ℝ), 1 < α → α < 5 / 4 → ∀ {k N : ℕ} (c : FracCellData k N), IsFracCell α c →
    ∀ p ∈ box (c.toCertData α).radius, ∀ v G H, IsSecondOrderField (c.toCertData α).order v G H → ∀ P,
      IsWeakFractionalPower α v P → MemLp (driftField α ((c.toCertData α).rotationRate p) v G) 2 volume →
      ∀ κ : Fin k → ℝ, vecNorm (fun i => (c.toCertData α).modelPin p v i - (c.toCertData α).pins G i)
        ≤ (c.toCertData α).pinLoss * (c.toCertData α).size G H κ

def SplitRowsStatement : Prop :=
  ∀ (α : ℝ), 1 < α → α < 5 / 4 → ∀ {k N : ℕ} (c : FracCellData k N), IsFracCell α c →
    ∀ v G H, IsSecondOrderField (c.toCertData α).order v G H → ∀ P, IsWeakFractionalPower α v P →
      (c.toCertData α).rows ((c.toCertData α).splitField P H) ≤ (c.toCertData α).splitBound * (c.toCertData α).splitEnergy P G H

def SmoothingLowerStatement : Prop :=
  ∀ (lam : ℝ), 0 < lam → ∀ φ : Space → Space, MemLp φ 2 volume →
    (∫ ξ, ratioFn lam (freqPow 2 ξ) * ‖(fieldSymbol φ : Space → Coef) ξ‖ ^ 2) ≤ smoothingForm lam φ

end CellCert

end Breakdown
