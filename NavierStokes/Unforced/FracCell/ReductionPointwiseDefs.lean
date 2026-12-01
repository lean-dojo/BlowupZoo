/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.CellDataDefs
public import NavierStokes.Unforced.FracCell.FormulaDataDefs
public import NavierStokes.Unforced.FracCell.StatementDefs

/-!
# Statements: polynomial bases of all degrees, and the weight and pointwise clauses of a cell

## Motivation

The bound of the quadratic form on one cell uses conditions for every angular mode and every
pair of polynomial degrees, and inequalities at every point of the cell. The cell system gives
only finitely many numbers for each cell. This module states the propositions that bridge the
two: the extension of given polynomial bases to all degrees, and the weight clauses and
pointwise inequalities that follow from finitely many tests. It serves the analogue with
fractional dissipation, in the reduction of the conditions of one cell to finitely many tests
(question `unforced`). The module is also in the import closure of the cell layer of the
unforced equations.

## The idea

For a weight `w` on an interval, `orthoFamily w a b` is the Gram-Schmidt family of the
monomials for the pairing `∫_a^b w P Q`. Bases that are given and orthonormal up to a degree `D`
are kept up to `D` and continued by this family (`extendBases`). The weights of a cell
(`CellScalars`) depend on the angular mode `n` and on two degrees `j`, `l`. `IsWeightForm` says
that they are given by formulas in finitely many numbers (`WeightData`): constants for the
resolved modes `|n| ≤ J`, and explicit functions of the mode number for the others.
`IsWeightTests` and `IsResolvedTests` are finite lists of inequalities between these numbers.
The statements say that the form and the tests imply the weight clauses for all `n`, `j`, `l`,
and inequalities between the density of the form and the loss terms at every point of the
rectangle of the cell.

## Main results

The module has only definitions. The five listed here are propositions.

* **definition** `Breakdown.CellCert.Reduction.OrthoFamilyStatement`: for a measurable weight
  `w` on `[a, b]`, `a < b`, that is nonnegative on `[a, b]`, positive on `(a, b)` and continuous
  on `[a, b]`: `orthoFamily w a b n` has degree `n` and a positive leading coefficient, and
  `polyPair w a b` of two members of the family is `1` if they are equal and `0` otherwise.
* **definition** `Breakdown.CellCert.Reduction.ExtendBasesStatement`: for a cell box `K` and
  bases `B₀` with `IsGivenBases K D B₀`, the bases `extendBases K D B₀` satisfy `IsCellBases K`
  and have the coefficients of `B₀` up to the degree `D`.
* **definition** `Breakdown.CellCert.Reduction.WeightClausesStatement`: `IsCellBox K`,
  `IsWeightForm c K S W` and `IsWeightTests α c K S W` imply the weight clauses of the cell: the
  unresolved modes have mode number at least `3`; the energy weight is positive and at most
  `innerWeight - coercivity`; the vorticity weight lies between `0` and
  `splitVisc - innerWeight`; the weights are even in `n`; the tail shift is nonnegative and
  vanishes for unresolved modes; and `symWeight`, `antiWeight` and `velWeight` are at least
  `weightFloor` and at most the formulas that the statement names, for the modes and degrees
  that it lists.
* **definition** `Breakdown.CellCert.Reduction.UnresolvedPointwiseStatement`: under the same
  hypotheses, for an unresolved mode `n`, a point `p = (r, z)` of the rectangle with `r ≠ 0`, a
  trace free matrix `s` and a vector `v` with `turnVec (azimuth m n) v = r · s(·, 1)`:
  `0 ≤ rHat (densityForm - supremumLoss - penalty) + curlAbsorb n · curlSq s +
  strainAbsorb n · sumSq s`. The penalty is absent for the modes of the band.
* **definition** `Breakdown.CellCert.Reduction.ResolvedPointwiseStatement`: under the same
  hypotheses and `IsResolvedTests α c S W aS lowConst`, for a resolved mode `n` and a point `p`
  of the rectangle: the value of the matrix `localMatrix n p` on the pair `(s, v)` is at most
  `densityForm c α p s`; and for `r ≠ 0` and trace free `s`,
  `0 ≤ rHat · pairLoss + curlAbsorb n · curlSq s + strainAbsorb n · sumSq s +
  velocityAbsorb n · vecSq v`.

## Relations

Uses `orthoFamily`, `extendBases`, `WeightData`, `IsWeightForm`, `IsWeightTests` and
`IsResolvedTests` of `NavierStokes.Unforced.FracCell.StatementDefs`, and the scalars of a cell
with `densityForm`, `supremumLoss` and `pairLoss` of
`NavierStokes.Unforced.FracCell.CellDataDefs`. The statements are proved in
`NavierStokes.Unforced.FracCell.ReductionPointwiseOrthoFamily`,
`NavierStokes.Unforced.FracCell.ReductionPointwiseExtendBases_of`,
`NavierStokes.Unforced.FracCell.ReductionPointwiseWeightClauses_of`,
`NavierStokes.Unforced.FracCell.ReductionPointwiseUnresolvedPointwise_of` and
`NavierStokes.Unforced.FracCell.ReductionPointwiseResolvedPointwise_of`.
`NavierStokes.Unforced.FracCell.CellSystemDefs` and
`NavierStokes.Unforced.FracCell.ReductionFarDefs` also import the module.

## What stays open

Nothing is proved here: the module only states the propositions.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace Breakdown

namespace CellCert

namespace Reduction

open SteadyCert Assembly CellAnalysis

def OrthoFamilyStatement : Prop :=
  ∀ (w : ℝ → ℝ) (a b : ℝ), a < b → Measurable w → (∀ x ∈ Set.Icc a b, 0 ≤ w x) →
    (∀ x ∈ Set.Ioo a b, 0 < w x) → ContinuousOn w (Set.Icc a b) →
    ∀ n, (orthoFamily w a b n).natDegree = n ∧ 0 < (orthoFamily w a b n).coeff n ∧
      ∀ n', polyPair w a b (orthoFamily w a b n) (orthoFamily w a b n') = if n = n' then 1 else 0

def ExtendBasesStatement : Prop :=
  ∀ (K : CellBox) (D : ℕ) (B₀ : CellBases), IsCellBox K → IsGivenBases K D B₀ →
    IsCellBases K (extendBases K D B₀) ∧
      (∀ j ≤ D, ∀ i, (extendBases K D B₀).radialCoef j i = B₀.radialCoef j i) ∧
      (∀ l ≤ D, ∀ i, (extendBases K D B₀).heightCoef l i = B₀.heightCoef l i)

def WeightClausesStatement : Prop :=
  ∀ (α : ℝ) {k N : ℕ} (c : FracCellData k N) (K : CellBox) (S : CellScalars) (W : WeightData),
    IsCellBox K → IsWeightForm c K S W → IsWeightTests α c K S W →
      (∀ n ∉ S.resolved, (3 : ℝ) ≤ modeNumber c.order n) ∧
      (∀ n, 0 < S.energyWeight n) ∧ (∀ n, S.energyWeight n ≤ c.innerWeight - c.coercivity) ∧
      (∀ n, 0 ≤ S.vorticityWeight n) ∧ (∀ n, S.vorticityWeight n ≤ c.splitVisc - c.innerWeight) ∧
      (∀ n, S.energyWeight (-n) = S.energyWeight n ∧ S.vorticityWeight (-n) = S.vorticityWeight n ∧
        S.curlAbsorb (-n) = S.curlAbsorb n ∧ S.strainAbsorb (-n) = S.strainAbsorb n ∧
        S.velocityAbsorb (-n) = S.velocityAbsorb n ∧ S.tailShift (-n) = S.tailShift n) ∧
      (∀ n, 0 ≤ S.tailShift n) ∧ (∀ n ∉ S.resolved, S.tailShift n = 0) ∧
      (∀ n j l, (n ∉ S.resolved ∨ S.degHigh < max j l) →
        S.weightFloor ≤ S.symWeight n j l ∧
          S.symWeight n j l ≤ S.energyWeight n * (CellScalars.tailLam K j l
            + CellBox.angularWeight K n * (max (modeNumber c.order n - 2) 0) ^ 2) - S.strainAbsorb n - S.tailShift n) ∧
      (∀ n j l, (n ∉ S.resolved ∨ S.degHigh < max j l) →
        S.weightFloor ≤ S.antiWeight n j l ∧
          S.antiWeight n j l ≤ (S.energyWeight n + 2 * S.vorticityWeight n) * (CellScalars.tailLam K j l
            + CellBox.angularWeight K n * (max (modeNumber c.order n - 1) 0) ^ 2)
            - 2 * S.curlAbsorb n - S.strainAbsorb n - S.tailShift n) ∧
      (∀ n ∈ S.resolved, ∀ j l, S.degHigh ≤ max j l →
        S.weightFloor ≤ S.velWeight n j l ∧
          S.velWeight n j l ≤ S.tailShift n * (if S.degHigh ≤ j then radialEigen K j else heightEigen K l)
            - S.velocityAbsorb n)

def UnresolvedPointwiseStatement : Prop :=
  ∀ (α : ℝ) {k N : ℕ} (c : FracCellData k N) (K : CellBox) (S : CellScalars) (W : WeightData),
    IsCellBox K → IsWeightForm c K S W → IsWeightTests α c K S W →
    ∀ n ∉ S.resolved, ∀ p ∈ K.rect, p.1 ≠ 0 → ∀ (s : Fin 3 → Fin 3 → ℂ) (v : Fin 3 → ℂ), IsTraceFree s →
      turnVec (azimuth c.order n) v = (fun a => (p.1 : ℂ) * s a 1) →
      0 ≤ CellScalars.rHat K p * (CellScalars.densityForm c α p s
            - supremumLoss (S.strainBound p) (S.meanGradBound p) (S.waveGradBound p) S.splitLength s v
            - (if n ∈ S.band then 0 else S.penalty s v))
        + S.curlAbsorb n * curlSq s + S.strainAbsorb n * sumSq s

def ResolvedPointwiseStatement : Prop :=
  ∀ (α : ℝ) {k N : ℕ} (c : FracCellData k N) (K : CellBox) (S : CellScalars) (W : WeightData) (aS lowConst : ℝ),
    IsCellBox K → IsWeightForm c K S W → IsWeightTests α c K S W → IsResolvedTests α c S W aS lowConst →
      (∀ n ∈ S.resolved, ∀ p ∈ K.rect, ∀ (s : Fin 3 → Fin 3 → ℂ) (v : Fin 3 → ℂ),
        sesqValue (S.localMatrix n p) (pairVec s v) ≤ CellScalars.densityForm c α p s) ∧
      ∀ n ∈ S.resolved, ∀ p ∈ K.rect, p.1 ≠ 0 → ∀ (s : Fin 3 → Fin 3 → ℂ) (v : Fin 3 → ℂ), IsTraceFree s →
        0 ≤ CellScalars.rHat K p * CellScalars.pairLoss S n p s v + S.curlAbsorb n * curlSq s
          + S.strainAbsorb n * sumSq s + S.velocityAbsorb n * vecSq v

structure ModelModes {k N : ℕ} (c : FracCellData k N) (K : CellBox) where
  support : Finset ℤ
  vanish : ∀ d ∉ support, ∀ p ∈ Set.Ioo K.r₁ K.r₂ ×ˢ Set.Ioo K.z₁ K.z₂, p.1 ≠ 0 → modeVec c.order d c.modelVelocity p.1 p.2 = 0 ∧
    modeVec c.order d c.modelCurl p.1 p.2 = 0 ∧ modeMat c.order d c.modelStrain p.1 p.2 = 0 ∧
    modeMat c.order d c.modelCurlGrad p.1 p.2 = 0

end Reduction

end CellCert

end Breakdown
