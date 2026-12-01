/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.EnergyDefs

/-!
# Statements: the energy forms of a cell as matrices on finitely many data

## Motivation

The local form of a cell is defined with integrals and suprema over polynomials on the
rectangle. The cell calculus replaces it by a Hermitian matrix on finitely many data of the
field: coefficients of the low parts and moments on the faces. This module states, piece by
piece, that the matrix evaluated at the data equals the corresponding part of the local form,
and the resulting bound. It serves the analogue with fractional dissipation, in the bound of
one cell (question `unforced`); the cell layer of the unforced equations uses it too.

## The idea

`EnergySetting` collects the hypotheses of all the statements: a cell box with bases and cell
scalars, form data, a field of second order `(v, G, H)`, an index of the low data that matches
the resolved modes and the degrees of the scalars, and a vector `u` that represents the field:
its entries are the coefficients of the gradient modes and of the velocity modes, and its face
rows give the face moments. For a constant array `C`, `strainField n G C` is the combination
`∑ C a b · gradMode n a b`, and `radialField`, `heightField`, `angularField` are the same
combinations of the modes of the second derivative in the three directions. Each statement is
an identity `quadFormValue M u = (a term of the local form)` for an explicit matrix `M`.

## Main results

* **definition** `Breakdown.CellCert.CellEnergy.EnergySetting`: the common hypotheses, as a
  structure with nine fields.
* **definition** `Breakdown.CellCert.CellEnergy.ComponentRadialStatement`,
  `Breakdown.CellCert.CellEnergy.ComponentHeightStatement`,
  `Breakdown.CellCert.CellEnergy.ComponentAngularStatement`: the matrices of the radial, the
  height and the angular energy of a component give `K.radialEnergy`, `K.heightEnergy` and
  `K.angularEnergy` of the fields above.
* **definition** `Breakdown.CellCert.CellEnergy.AngularFrameStatement`: almost everywhere on
  the rectangle, the angular mode of the second derivative is a fixed combination, depending
  on the frequency, of the entries of the gradient mode.
* **definition** `Breakdown.CellCert.CellEnergy.TopFormStatement`,
  `Breakdown.CellCert.CellEnergy.EnergyFormStatement`: the top form gives the sum of
  `K.topPart`, and the energy form gives `energyTerm`.
* **definition** `Breakdown.CellCert.CellEnergy.ClassFormStatement`,
  `Breakdown.CellCert.CellEnergy.PairFormStatement`: the class form gives `classTerm`, for
  classes with `IsClassRegular`, and the pair form gives `localPairForm`.
* **definition** `Breakdown.CellCert.CellEnergy.CrossFormStatement`: the local form at the
  data with `κ` and `ζ` is the value of `energyForm - classForm + pairForm` plus `linearTerm`.
* **definition** `Breakdown.CellCert.CellEnergy.LocalFormBoundStatement`: under the hypotheses
  of the setting and `IsClassRegular`, the local form at the data `(u, κ, ζ)` is at most
  `localCellForm c K S Cl κ ζ v G H`.

The module has 5 further definitions: `IsClassRegular` and the four combinations of modes.

## Relations

The matrices and the relation `Represents` are defined in
`NavierStokes.Unforced.FracCell.StatementDefs` and `NavierStokes.Unforced.FracCell.EnergyDefs`,
the parts of the local form in `NavierStokes.Unforced.FracCell.CellDataDefs`. The statements
are proved in the modules with the prefix `Energy`, among them
`NavierStokes.Unforced.FracCell.EnergyRadial`, `NavierStokes.Unforced.FracCell.EnergyHeight`,
`NavierStokes.Unforced.FracCell.EnergyAngular` and
`NavierStokes.Unforced.FracCell.EnergyAssembly`, and in
`NavierStokes.Unforced.FracCell.LocalFormBound`;
`NavierStokes.Unforced.FracCell.CellAnalysisAssembly` composes them.

## What stays open

The module states the propositions and proves none.
-/

@[expose] public section

open MeasureTheory Matrix

noncomputable section

namespace Breakdown

namespace CellCert

namespace CellEnergy

open CellAnalysis CellFormula SteadyCert Assembly

structure EnergySetting (α : ℝ) {D : Type} [Fintype D] [DecidableEq D] {k N : ℕ} (c : FracCellData k N)
    (K : CellBox) (B : CellBases) (S : CellScalars) {modes : Finset ℤ} {Q q : ℕ} (I : LowIndex D modes Q q)
    (v : Space → Space) (G : Space → (Space →L[ℝ] Space)) (H : Space → (Space →L[ℝ] Space →L[ℝ] Space))
    (u : D → ℂ) : Prop where
  modes_eq : modes = S.resolved
  degHigh_eq : Q = S.degHigh
  degLow_eq : q = S.degLow
  box : IsCellBox K
  bases : IsCellBases K B
  scalars : IsCellScalars α c K S
  field : IsSecondOrderField c.order v G H
  represents : Represents K B I c.order v G H u
  form : IsFormData α c

def IsClassRegular (K : CellBox) (Cl : CellClasses) : Prop :=
  ∀ i, Measurable (Cl.strainDev i) ∧ Measurable (Cl.gradDev i) ∧ Measurable (Cl.velocityDev i) ∧
    Measurable (Cl.curlDev i) ∧ ∃ C : ℝ, ∀ p ∈ K.rect, |Cl.strainDev i p| ≤ C ∧ |Cl.gradDev i p| ≤ C ∧
      |Cl.velocityDev i p| ≤ C ∧ |Cl.curlDev i p| ≤ C

def strainField (m : ℕ) (n : ℤ) (G : Space → (Space →L[ℝ] Space)) (C : Fin 3 → Fin 3 → ℂ) (p : ℝ × ℝ) : ℂ :=
  ∑ a : Fin 3, ∑ b : Fin 3, C a b * gradMode m n G a b p

def radialField (m : ℕ) (n : ℤ) (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)) (C : Fin 3 → Fin 3 → ℂ)
    (p : ℝ × ℝ) : ℂ :=
  ∑ a : Fin 3, ∑ b : Fin 3, C a b * radialGradMode m n H a b p

def heightField (m : ℕ) (n : ℤ) (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)) (C : Fin 3 → Fin 3 → ℂ)
    (p : ℝ × ℝ) : ℂ :=
  ∑ a : Fin 3, ∑ b : Fin 3, C a b * heightGradMode m n H a b p

def angularField (m : ℕ) (n : ℤ) (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)) (C : Fin 3 → Fin 3 → ℂ)
    (p : ℝ × ℝ) : ℂ :=
  ∑ a : Fin 3, ∑ b : Fin 3, C a b * angularGradMode m n H a b p

open Classical in
def ComponentRadialStatement : Prop :=
  ∀ (α : ℝ) {D : Type} [Fintype D] [DecidableEq D] {k N : ℕ} (c : FracCellData k N) (K : CellBox) (B : CellBases)
    (S : CellScalars) {modes : Finset ℤ} {Q q : ℕ} (I : LowIndex D modes Q q) (v : Space → Space)
    (G : Space → (Space →L[ℝ] Space)) (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)) (u : D → ℂ),
    EnergySetting α c K B S I v G H u → ∀ (n : modes) (C : Fin 3 → Fin 3 → ℂ),
      quadFormValue (radialProjForm K B I n C + (if K.r₁ = 0 then 0 else radialInnerForm K B I n C)
          + radialOuterForm K B I n C) u =
        K.radialEnergy Q q (strainField c.order n G C) (radialField c.order n H C)

open Classical in
def ComponentHeightStatement : Prop :=
  ∀ (α : ℝ) {D : Type} [Fintype D] [DecidableEq D] {k N : ℕ} (c : FracCellData k N) (K : CellBox) (B : CellBases)
    (S : CellScalars) {modes : Finset ℤ} {Q q : ℕ} (I : LowIndex D modes Q q) (v : Space → Space)
    (G : Space → (Space →L[ℝ] Space)) (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)) (u : D → ℂ),
    EnergySetting α c K B S I v G H u → ∀ (n : modes) (C : Fin 3 → Fin 3 → ℂ),
      quadFormValue (heightProjForm K B I n C + (if K.r₁ = 0 then 0 else heightInnerForm K B I n C)
          + heightOuterForm K B I n C) u =
        K.heightEnergy Q q (strainField c.order n G C) (heightField c.order n H C)

def AngularFrameStatement : Prop :=
  ∀ (α : ℝ) {D : Type} [Fintype D] [DecidableEq D] {k N : ℕ} (c : FracCellData k N) (K : CellBox) (B : CellBases)
    (S : CellScalars) {modes : Finset ℤ} {Q q : ℕ} (I : LowIndex D modes Q q) (v : Space → Space)
    (G : Space → (Space →L[ℝ] Space)) (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)) (u : D → ℂ),
    EnergySetting α c K B S I v G H u → ∀ (n : ℤ) (a b : Fin 3),
      ∀ᵐ p ∂(volume.restrict K.rect),
        angularGradMode c.order n H a b p =
          ∑ a' : Fin 3, ∑ b' : Fin 3, angularComb (azimuth c.order n) a b a' b' * gradMode c.order n G a' b' p

open Classical in
def ComponentAngularStatement : Prop :=
  ∀ (α : ℝ) {D : Type} [Fintype D] [DecidableEq D] {k N : ℕ} (c : FracCellData k N) (K : CellBox) (B : CellBases)
    (S : CellScalars) {modes : Finset ℤ} {Q q : ℕ} (I : LowIndex D modes Q q) (v : Space → Space)
    (G : Space → (Space →L[ℝ] Space)) (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)) (u : D → ℂ),
    EnergySetting α c K B S I v G H u → ∀ (n : modes) (C : Fin 3 → Fin 3 → ℂ),
      quadFormValue (if K.r₁ = 0 then angularAxisForm K B I n (angularArray (azimuth c.order n) C)
          else angularOffForm K B I n (angularArray (azimuth c.order n) C)) u =
        K.angularEnergy Q (angularField c.order n H C)

def TopFormStatement : Prop :=
  ∀ (α : ℝ) {D : Type} [Fintype D] [DecidableEq D] {k N : ℕ} (c : FracCellData k N) (K : CellBox) (B : CellBases)
    (S : CellScalars) {modes : Finset ℤ} {Q q : ℕ} (I : LowIndex D modes Q q) (v : Space → Space)
    (G : Space → (Space →L[ℝ] Space)) (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)) (u : D → ℂ),
    EnergySetting α c K B S I v G H u → ∀ n : modes,
      quadFormValue (topForm I n) u =
        ∑ a : Fin 3, K.topPart Q (gradMode c.order n G a 0) (gradMode c.order n G a 2)

def ClassFormStatement : Prop :=
  ∀ (α : ℝ) {D : Type} [Fintype D] [DecidableEq D] {k N : ℕ} (c : FracCellData k N) (K : CellBox) (B : CellBases)
    (S : CellScalars) (Cl : CellClasses) {modes : Finset ℤ} {Q q : ℕ} (I : LowIndex D modes Q q)
    (v : Space → Space) (G : Space → (Space →L[ℝ] Space)) (H : Space → (Space →L[ℝ] Space →L[ℝ] Space))
    (u : D → ℂ), EnergySetting α c K B S I v G H u → IsClassRegular K Cl →
      quadFormValue (classForm K B S Cl I) u = CellScalars.classTerm c K S Cl v G

def PairFormStatement : Prop :=
  ∀ (α : ℝ) {D : Type} [Fintype D] [DecidableEq D] {k N : ℕ} (c : FracCellData k N) (K : CellBox) (B : CellBases)
    (S : CellScalars) {modes : Finset ℤ} {Q q : ℕ} (I : LowIndex D modes Q q)
    (v : Space → Space) (G : Space → (Space →L[ℝ] Space)) (H : Space → (Space →L[ℝ] Space →L[ℝ] Space))
    (u : D → ℂ), EnergySetting α c K B S I v G H u →
      quadFormValue (pairForm c K B S I) u = CellScalars.localPairForm c K S v G

def CrossFormStatement : Prop :=
  ∀ (α : ℝ) {D : Type} [Fintype D] [DecidableEq D] {k N : ℕ} (c : FracCellData k N) (K : CellBox) (B : CellBases)
    (S : CellScalars) (Cl : CellClasses) {modes : Finset ℤ} {Q q : ℕ} (I : LowIndex D modes Q q)
    (v : Space → Space) (G : Space → (Space →L[ℝ] Space)) (H : Space → (Space →L[ℝ] Space →L[ℝ] Space))
    (u : D → ℂ), EnergySetting α c K B S I v G H u → ∀ κ ζ : Fin k → ℝ,
      quadFormValue (localForm c K B S Cl I) (dataVector u κ ζ) =
        quadFormValue (energyForm K B I c.order S.energyWeight S.vorticityWeight S.tailShift
            - classForm K B S Cl I + pairForm c K B S I) u
          + CellScalars.linearTerm c K S κ ζ G

def EnergyFormStatement : Prop :=
  ∀ (α : ℝ) {D : Type} [Fintype D] [DecidableEq D] {k N : ℕ} (c : FracCellData k N) (K : CellBox) (B : CellBases)
    (S : CellScalars) {modes : Finset ℤ} {Q q : ℕ} (I : LowIndex D modes Q q)
    (v : Space → Space) (G : Space → (Space →L[ℝ] Space)) (H : Space → (Space →L[ℝ] Space →L[ℝ] Space))
    (u : D → ℂ), EnergySetting α c K B S I v G H u →
      quadFormValue (energyForm K B I c.order S.energyWeight S.vorticityWeight S.tailShift) u =
        CellScalars.energyTerm c K S G H

end CellEnergy

end CellCert

end Breakdown

namespace Breakdown.CellCert.CellEnergy

open CellAnalysis CellFormula SteadyCert Assembly

def LocalFormBoundStatement : Prop :=
  ∀ (α : ℝ) {D : Type} [Fintype D] [DecidableEq D] {k N : ℕ} (c : FracCellData k N)
    (K : CellBox) (B : CellBases) (S : CellScalars) (Cl : CellClasses)
    {modes : Finset ℤ} {Q q : ℕ} (I : LowIndex D modes Q q), modes = S.resolved → Q = S.degHigh →
    q = S.degLow → IsCellBox K → IsCellBases K B →
    IsCellScalars α c K S → IsFormData α c → IsClassRegular K Cl → ∀ (v : Space → Space) (G : Space → (Space →L[ℝ] Space))
    (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)), SteadyCert.IsSecondOrderField c.order v G H →
    ∀ (u : D → ℂ), Represents K B I c.order v G H u → ∀ (κ ζ : Fin k → ℝ),
    quadFormValue (localForm c K B S Cl I) (dataVector u κ ζ) ≤
      CellScalars.localCellForm c K S Cl κ ζ v G H

end Breakdown.CellCert.CellEnergy

