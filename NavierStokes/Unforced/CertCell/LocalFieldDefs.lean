/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.StCoordsProof
public import NavierStokes.Unforced.FracCell.ResolvedEnergySt
public import NavierStokes.Unforced.FracCell.VelocityTailSt
public import NavierStokes.Unforced.FracCell.ModeRadialWeak
public import NavierStokes.Unforced.FracCell.StHeightModeIbp
public import NavierStokes.Unforced.FracCell.StAngularMode
public import NavierStokes.Unforced.FracCell.StCornerModesOpen
public import NavierStokes.Unforced.Space.Coord
public import NavierStokes.Unforced.Space.Measure
public import NavierStokes.Unforced.FracCert.DefsLemmas

/-!
# Local fields of second order and the statements of the cell calculus for them

A local field of second order is a velocity `v` with weak gradient `G` and weak second derivative
`H`, with `v ∈ L⁶`, `G` and `H` square integrable and the trace of `G` zero, and no symmetry
assumed. `Breakdown.CertCell.LocalField.IsLocalSecondOrderField` is this class, and the propositions
of the file state the facts about one cell that the cell calculus needs for it; none is proved here.
`NavierStokes.Unforced.CertCell.LocalRelations`,
`NavierStokes.Unforced.CertCell.LocalModeIntegrable` and
`NavierStokes.Unforced.CertCell.LocalModeWeak` are among the modules that prove them.

## Motivation

The cell calculus of the fractional folders is stated for fields with the symmetry of a class:
invariance under the rotation by `2π/m` about the axis and under the mirror `z ↦ -z`. The cell
layer of the unforced equations applies the same calculus to the cosine and sine harmonics in
time of a periodic field, and for these the symmetry is not assumed. This module defines the
class of fields without the symmetry and states, for this class, the facts about one cell that
the calculus needs. It serves the cell calculus of the cell layer (question `unforced`).

## The idea

`IsLocalSecondOrderField v G H` keeps every clause of `Breakdown.SteadyCert.IsSecondOrderField`
except the symmetry: `v`, `G`, `H` are measurable, `v ∈ L⁶`, `G` and `H` are square integrable,
`G` is the weak gradient of `v`, `H` is the weak gradient of `G`, and the trace of `G` is zero
almost everywhere. The statements are about the angular Fourier coefficients ("modes") of such
a field in cylindrical coordinates. For an azimuthal order `m` and an integer `n`, `modeVec`,
`gradMode` and `modeThird` are the coefficients of frequency `n m` of the components of `v`,
`G` and `H` in the frame (radial, angular, axial). They are functions of `(r, z)` in the half
plane. A cell is a rectangle `[r₁, r₂] × [z₁, z₂]` of the half plane (`CellBox`). Most
propositions repeat a statement of the folder `FracCell` with the local class in place of the
symmetric one, for example `ModeSquareIntegrableStatement`.

## Main results

The declarations listed are definitions: one structure and propositions. The module proves
none of the propositions.

* **definition** `Breakdown.CertCell.LocalField.IsLocalSecondOrderField`: the class described
  above, for `v : Space → Space` with `G` and `H`.
* **definition** `Breakdown.CertCell.LocalField.IsLocalAdmissible`: a field tuple whose velocity,
  gradient and second derivative form a local field of second order and whose last component,
  the pressure gradient, is a gradient field in the weak sense (`IsGradientField`).
* **definition** `Breakdown.CertCell.LocalField.LocalRelationsHoldStatement`: for every cell
  layout `L` (`IsCellLayout c K S B L`) and every locally admissible tuple `x`, each relation
  row of the layout annihilates the true data: `∑ d, L.relationRow ρ d * L.trueData x d = 0`.
  Ten further propositions, from `LocalRelRadialCoefStatement` to `LocalRelSideSplitStatement`,
  state this for one family of rows each.
* **definition** `Breakdown.CertCell.LocalField.LocalModeIntegrableStatement`: on the rectangle
  of a cell box the modes of `v` and of `G`, times the line weight (`r` on a cell that touches
  the axis, `1` otherwise), are integrable. `LocalModeStripIntegrableStatement`,
  `LocalModeRectIntegrableStatement` and `LocalAxisModeIntegrableStatement` are the variants on
  `[0, R] × [z₁, z₂]`, on the box of a layout, and with the weight `r`.
* **definition** `Breakdown.CertCell.LocalField.LocalModeWeakIdentityStatement`: against smooth
  test functions with compact support in `r > 0`, the mode of the component `a` of `v` has the
  weak derivatives `gradMode m n G a 0` in `r` and `gradMode m n G a 2` in `z`, and
  `modeThird m n H a 0 2` is the weak derivative in `r` of `gradMode m n G a 2` and in `z` of
  `gradMode m n G a 0`.
* **definition** `Breakdown.CertCell.LocalField.LocalAngularModeStatement`: at almost every
  point with `r > 0`, the modes of the angular column of `G` are given by the modes of `v`:
  `r G₀₁ = i n m v₀ - v₁`, `r G₁₁ = i n m v₁ + v₀`, `r G₂₁ = i n m v₂`.
* **definition** `Breakdown.CertCell.LocalField.LocalModeRadialWeakStatement` and
  `Breakdown.CertCell.LocalField.LocalHeightModeIbpStatement`: integration by parts on a cell
  box, in `r` against `ψ(r) t(z)` with `ψ` zero on both radial faces, and in `z` against
  `f(r) h(z)` with `h` zero on both height faces and with the line weight.
* **definition** `Breakdown.CertCell.LocalField.LocalCylinderFluxStatement`: for the mode
  `n = 0`, the flux through the side `r = R` of the cylinder `[0, R] × [z₁, z₂]` plus the
  fluxes through its top and its bottom is zero; the fluxes are written as strip moments.
  `LocalStripTraceStatement`, `LocalRadialFluxStatement` and `LocalAxisFluxStatement` are the
  companion identities for the traces on the surfaces `r = const`.

There are 6 further propositions of the same kind: square integrability and integration by
parts for linear combinations of the entries, the vanishing trace of the modes of `G`, and an
identity in `z` on the sides.

* **general lemma** `Breakdown.CertCell.LocalField.locSecond`,
  `Breakdown.CertCell.LocalField.locGrad`, `Breakdown.CertCell.LocalField.locSecondCol`,
  `Breakdown.CertCell.LocalField.weakGradOp`, in the last section of the file: basic facts that
  several modules use. Each has its own docstring.

## Relations

The symmetric class and the weak derivatives are defined in
`NavierStokes.Unforced.FracCert.Defs`; the modes, cell boxes and cell layouts in
`NavierStokes.Unforced.FracCell.StatementDefs` and in the statement modules of `FracCell` that
this module imports. The propositions are proved in
`NavierStokes.Unforced.CertCell.LocalModeIntegrable`,
`NavierStokes.Unforced.CertCell.LocalModeWeak`,
`NavierStokes.Unforced.CertCell.LocalResolvedEnergy`,
`NavierStokes.Unforced.CertCell.LocalRelationsA`,
`NavierStokes.Unforced.CertCell.LocalRelationsB`,
`NavierStokes.Unforced.CertCell.LocalRelationsTurnSide` and
`NavierStokes.Unforced.CertCell.LocalRelations`.
`NavierStokes.Unforced.CertCell.LocalFieldDefs2` continues the list of statements, and
`NavierStokes.Unforced.CertCell.CellCalculusStatements` uses the class and four of the
propositions. `Breakdown.CertCell.LocalField.IsLocalSecondOrderField` is used in 52 modules.

## What stays open

Apart from the basic lemmas of its last section, the module only states propositions. The modules
named under Relations prove them for every local field of second order. -/

@[expose] public section

open scoped ContDiff
open MeasureTheory Matrix Set

noncomputable section

namespace Breakdown

namespace CertCell

namespace LocalField

open SteadyCert CellCert CellCert.Assembly CellCert.CellAnalysis CellCert.CellFormula

/-- A local field of second order: a velocity `v` with weak gradient `G` and weak second derivative
`H`, with no symmetry assumed. The fields `v`, `G` and `H` are measurable, `v` is in `L⁶`, `G` and
`H` are square integrable, and the trace of `G` is zero almost everywhere. -/
structure IsLocalSecondOrderField (v : Space → Space) (G : Space → (Space →L[ℝ] Space))
    (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)) : Prop where
  measurable_velocity : AEStronglyMeasurable v volume
  measurable_gradient : AEStronglyMeasurable G volume
  measurable_second : AEStronglyMeasurable H volume
  velocity_six : MemLp v 6 volume
  gradient_two : Integrable (fun y => entrySq (G y))
  second_two : Integrable (fun y => ∑ i : Fin 3, ∑ j : Fin 3, ‖H y (unitVector i) (unitVector j)‖ ^ 2)
  weak_gradient : IsWeakGradientOf v G
  weak_second : IsWeakSecondDerivOf G H
  divergence : ∀ᵐ y ∂volume, ∑ i : Fin 3, inner ℝ (G y (unitVector i)) (unitVector i) = 0

/-- A field tuple `x` whose first three components form a local field of second order and whose last
component is a gradient field. That is, `IsLocalSecondOrderField x.1 x.2.1 x.2.2.1` for the
velocity, the gradient and the second derivative, and `IsGradientField x.2.2.2.2` for the pressure
gradient, a gradient in the weak sense. -/
def IsLocalAdmissible {k : ℕ} (x : FieldTuple k) : Prop :=
  IsLocalSecondOrderField x.1 x.2.1 x.2.2.1 ∧ IsGradientField x.2.2.2.2

/-- The proposition that each relation row of a cell layout annihilates the true data of a locally
admissible tuple. That is, `∑ d, L.relationRow ρ d * L.trueData x d = 0` for every `ρ : L.RelIndex`,
every layout `L` with `IsCellLayout c K S B L` and every `x` with `IsLocalAdmissible x`. Ten further
propositions, from `LocalRelRadialCoefStatement` to `LocalRelSideSplitStatement`, state this for one
family of rows each. -/
def LocalRelationsHoldStatement : Prop :=
  ∀ {k N : ℕ} (c : FracCellData k N) (K : CellBox) (S : CellScalars) (B : CellBases) (L : CellLayout),
    IsCellLayout c K S B L → ∀ x : FieldTuple k, IsLocalAdmissible x →
      ∀ ρ : L.RelIndex, ∑ d, L.relationRow ρ d * L.trueData x d = 0

def LocalRelRadialCoefStatement : Prop :=
  ∀ {k N : ℕ} (c : FracCellData k N) (K : CellBox) (S : CellScalars) (B : CellBases) (L : CellLayout),
    IsCellLayout c K S B L → ∀ x : FieldTuple k, IsLocalAdmissible x →
      ∀ ρ, (∑ d, L.relationRow (Sum.inl ρ) d * L.trueData x d) = 0

def LocalRelHeightCoefStatement : Prop :=
  ∀ {k N : ℕ} (c : FracCellData k N) (K : CellBox) (S : CellScalars) (B : CellBases) (L : CellLayout),
    IsCellLayout c K S B L → ∀ x : FieldTuple k, IsLocalAdmissible x →
      ∀ ρ, (∑ d, L.relationRow (Sum.inr (Sum.inl ρ)) d * L.trueData x d) = 0

def LocalRelTurnStatement : Prop :=
  ∀ {k N : ℕ} (c : FracCellData k N) (K : CellBox) (S : CellScalars) (B : CellBases) (L : CellLayout),
    IsCellLayout c K S B L → ∀ x : FieldTuple k, IsLocalAdmissible x →
      ∀ ρ, (∑ d, L.relationRow (Sum.inr (Sum.inr (Sum.inl ρ))) d * L.trueData x d) = 0

def LocalRelTraceStatement : Prop :=
  ∀ {k N : ℕ} (c : FracCellData k N) (K : CellBox) (S : CellScalars) (B : CellBases) (L : CellLayout),
    IsCellLayout c K S B L → ∀ x : FieldTuple k, IsLocalAdmissible x →
      ∀ ρ, (∑ d, L.relationRow (Sum.inr (Sum.inr (Sum.inr (Sum.inl ρ)))) d * L.trueData x d) = 0

def LocalRelZeroModeStatement : Prop :=
  ∀ {k N : ℕ} (c : FracCellData k N) (K : CellBox) (S : CellScalars) (B : CellBases) (L : CellLayout),
    IsCellLayout c K S B L → ∀ x : FieldTuple k, IsLocalAdmissible x →
      ∀ ρ, (∑ d, L.relationRow (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ρ))))) d * L.trueData x d) = 0

def LocalRelRadialSideStatement : Prop :=
  ∀ {k N : ℕ} (c : FracCellData k N) (K : CellBox) (S : CellScalars) (B : CellBases) (L : CellLayout),
    IsCellLayout c K S B L → ∀ x : FieldTuple k, IsLocalAdmissible x →
      ∀ ρ, (∑ d, L.relationRow (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ρ)))))) d
        * L.trueData x d) = 0

def LocalRelHeightSideStatement : Prop :=
  ∀ {k N : ℕ} (c : FracCellData k N) (K : CellBox) (S : CellScalars) (B : CellBases) (L : CellLayout),
    IsCellLayout c K S B L → ∀ x : FieldTuple k, IsLocalAdmissible x →
      ∀ ρ, (∑ d, L.relationRow (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ρ))))))) d
        * L.trueData x d) = 0

def LocalRelAxisStatement : Prop :=
  ∀ {k N : ℕ} (c : FracCellData k N) (K : CellBox) (S : CellScalars) (B : CellBases) (L : CellLayout),
    IsCellLayout c K S B L → ∀ x : FieldTuple k, IsLocalAdmissible x →
      ∀ ρ, (∑ d, L.relationRow (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
        (Sum.inl ρ)))))))) d * L.trueData x d) = 0

def LocalRelStreamStatement : Prop :=
  ∀ {k N : ℕ} (c : FracCellData k N) (K : CellBox) (S : CellScalars) (B : CellBases) (L : CellLayout),
    IsCellLayout c K S B L → ∀ x : FieldTuple k, IsLocalAdmissible x →
      ∀ ρ, (∑ d, L.relationRow (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
        (Sum.inr (Sum.inl ρ))))))))) d * L.trueData x d) = 0

def LocalRelSideSplitStatement : Prop :=
  ∀ {k N : ℕ} (c : FracCellData k N) (K : CellBox) (S : CellScalars) (B : CellBases) (L : CellLayout),
    IsCellLayout c K S B L → ∀ x : FieldTuple k, IsLocalAdmissible x →
      ∀ ρ, (∑ d, L.relationRow (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
        (Sum.inr (Sum.inr ρ))))))))) d * L.trueData x d) = 0

def LocalModeSquareIntegrableStatement : Prop :=
  ∀ (K : CellBox), IsCellBox K → ∀ (m : ℕ) (v : Space → Space) (G : Space → (Space →L[ℝ] Space))
    (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)), IsLocalSecondOrderField v G H →
      ∀ (n : ℤ) (κ : Fin 3 → Fin 3 → ℂ),
        AEStronglyMeasurable (comboGrad κ m n G) (volume.restrict K.rect) ∧
        IntegrableOn (fun p => K.lineWeight p.1 * ‖comboGrad κ m n G p‖ ^ 2) K.rect ∧
        ∀ c : Fin 3, AEStronglyMeasurable (comboThird κ m n H c) (volume.restrict K.rect) ∧
          IntegrableOn (fun p => p.1 * ‖comboThird κ m n H c p‖ ^ 2) K.rect

def LocalModeRadialPartsStatement : Prop :=
  ∀ (K : CellBox), IsCellBox K → ∀ (m : ℕ) (v : Space → Space) (G : Space → (Space →L[ℝ] Space))
    (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)), IsLocalSecondOrderField v G H →
      ∀ (n : ℤ) (κ : Fin 3 → Fin 3 → ℂ) (ψ : ℝ × ℝ → ℂ), ContDiff ℝ 1 ψ →
        (∀ z, ψ (K.r₁, z) = 0) → (∀ z, ψ (K.r₂, z) = 0) →
          ∫ p in K.rect, (K.lineWeight p.1 : ℂ) * comboThird κ m n H 0 p * ψ p
            = -∫ p in K.rect, comboGrad κ m n G p *
                CellBox.radialDeriv (fun p => (K.lineWeight p.1 : ℂ) * ψ p) p

def LocalModeHeightPartsStatement : Prop :=
  ∀ (K : CellBox), IsCellBox K → ∀ (m : ℕ) (v : Space → Space) (G : Space → (Space →L[ℝ] Space))
    (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)), IsLocalSecondOrderField v G H →
      ∀ (n : ℤ) (κ : Fin 3 → Fin 3 → ℂ) (ψ : ℝ × ℝ → ℂ), ContDiff ℝ 1 ψ →
        (∀ r, ψ (r, K.z₁) = 0) → (∀ r, ψ (r, K.z₂) = 0) →
          ∫ p in K.rect, (K.lineWeight p.1 : ℂ) * comboThird κ m n H 2 p * ψ p
            = -∫ p in K.rect, (K.lineWeight p.1 : ℂ) * comboGrad κ m n G p * CellBox.heightDeriv ψ p

def LocalModeGradSquareStatement : Prop :=
  ∀ (K : CellBox), IsCellBox K → ∀ (m : ℕ)
    (v : Space → Space) (G : Space → (Space →L[ℝ] Space)) (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)),
      IsLocalSecondOrderField v G H → ∀ (n : ℤ) (a b : Fin 3),
        AEStronglyMeasurable (gradMode m n G a b) (volume.restrict K.rect) ∧
        IntegrableOn (fun p => K.lineWeight p.1 * ‖gradMode m n G a b p‖ ^ 2) K.rect

def LocalModeRadialWeakStatement : Prop :=
  ∀ (K : CellBox), IsCellBox K → ∀ (m : ℕ) (v : Space → Space) (G : Space → (Space →L[ℝ] Space))
    (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)), IsLocalSecondOrderField v G H → ∀ (n : ℤ) (a : Fin 3),
      IntegrableOn (fun p : ℝ × ℝ => modeVec m n v p.1 p.2 a) K.rect ∧
      IntegrableOn (fun p : ℝ × ℝ => (K.lineWeight p.1 : ℂ) * gradMode m n G a 0 p) K.rect ∧
      ∀ ψ : ℝ → ℝ, ContDiff ℝ 1 ψ → ψ K.r₁ = 0 → ψ K.r₂ = 0 → ∀ t : ℝ → ℝ, Continuous t →
        ∫ p in K.rect, (((deriv ψ p.1 : ℝ) : ℂ) * modeVec m n v p.1 p.2 a + ((ψ p.1 : ℝ) : ℂ) * gradMode m n G a 0 p)
          * ((t p.2 : ℝ) : ℂ) = 0

def LocalModeRectIntegrableStatement : Prop :=
  ∀ {k N : ℕ} (c : FracCellData k N) (K : CellBox) (S : CellScalars) (B : CellBases) (L : CellLayout),
    IsCellLayout c K S B L → ∀ x : FieldTuple k, IsLocalAdmissible x → ∀ (n : ℤ) (a b : Fin 3),
      IntegrableOn (L.velMode n x a) K.rect ∧ IntegrableOn (L.gradModeOf n x a b) K.rect

def LocalModeTraceStatement : Prop :=
  ∀ (m : ℕ) (v : Space → Space) (G : Space → (Space →L[ℝ] Space))
    (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)), IsLocalSecondOrderField v G H →
    ∀ n : ℤ, ∀ᵐ p : ℝ × ℝ ∂volume, 0 < p.1 → ∑ a : Fin 3, gradMode m n G a a p = 0

def LocalStripTraceStatement : Prop :=
  ∀ (m : ℕ) (v : Space → Space) (G : Space → (Space →L[ℝ] Space))
    (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)), IsLocalSecondOrderField v G H →
    ∀ z₁ z₂ : ℝ, z₁ < z₂ → ∃ T : ℝ → ℂ, ∀ a b : ℝ, 0 ≤ a → a < b → ∀ α β : ℝ,
      ∫ p in Icc a b ×ˢ Icc z₁ z₂,
          ((α : ℂ) * modeVec m 0 v p.1 p.2 0 + ((α * p.1 + β : ℝ) : ℂ) * gradMode m 0 G 0 0 p)
        = ((α * b + β : ℝ) : ℂ) * T b - ((α * a + β : ℝ) : ℂ) * T a

def LocalRadialFluxStatement : Prop :=
  ∀ (m : ℕ) (v : Space → Space) (G : Space → (Space →L[ℝ] Space))
    (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)), IsLocalSecondOrderField v G H →
    ∀ (R o z₁ z₂ : ℝ), 0 < R → 0 ≤ o → o ≠ R → z₁ < z₂ →
      (R : ℂ) * radialStripMoment R o z₁ z₂ (fun p => modeVec m 0 v p.1 p.2 0) (gradMode m 0 G 0 0)
          (fun _ => 1)
        = ∫ p in Icc 0 R ×ˢ Icc z₁ z₂, (modeVec m 0 v p.1 p.2 0 + (p.1 : ℂ) * gradMode m 0 G 0 0 p)

def LocalHeightModeIbpStatement : Prop :=
  ∀ (m : ℕ) (n : ℤ) (v : Space → Space) (G : Space → (Space →L[ℝ] Space))
    (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)), IsLocalSecondOrderField v G H →
    ∀ K : CellBox, IsCellBox K → ∀ a : Fin 3,
      IntegrableOn (fun p : ℝ × ℝ => (K.lineWeight p.1 : ℂ) * gradMode m n G a 2 p) K.rect ∧
      ∀ f h : ℝ → ℝ, Continuous f → ContDiff ℝ 1 h → h K.z₁ = 0 → h K.z₂ = 0 →
        ∫ p in K.rect, (K.lineWeight p.1 : ℂ) * modeVec m n v p.1 p.2 a * ((f p.1 * deriv h p.2 : ℝ) : ℂ) =
          -∫ p in K.rect, (K.lineWeight p.1 : ℂ) * gradMode m n G a 2 p * ((f p.1 * h p.2 : ℝ) : ℂ)

def LocalAxisModeIntegrableStatement : Prop :=
  ∀ (m : ℕ) (v : Space → Space) (G : Space → (Space →L[ℝ] Space))
    (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)), IsLocalSecondOrderField v G H →
      ∀ (R z₁ z₂ : ℝ) (n : ℤ) (a b : Fin 3),
        IntegrableOn (fun p : ℝ × ℝ => (p.1 : ℂ) * gradMode m n G a b p) (Set.Icc 0 R ×ˢ Set.Icc z₁ z₂)

def LocalAxisFluxStatement : Prop :=
  ∀ (m : ℕ) (v : Space → Space) (G : Space → (Space →L[ℝ] Space))
    (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)), IsLocalSecondOrderField v G H →
      ∀ (R z₁ z₂ : ℝ), 0 < R → z₁ < z₂ → ∀ (t : ℝ → ℝ), Continuous t → ∀ (i : ℕ) (σ : Fin 2),
        ((R * R ^ i : ℝ) : ℂ) * radialStripMoment R 0 z₁ z₂
            (fun p => modeVec m 0 v p.1 p.2 (if σ = 0 then 0 else 1))
            (gradMode m 0 G (if σ = 0 then 0 else 1) 0) t
          = (∫ p in Set.Icc 0 R ×ˢ Set.Icc z₁ z₂, ((p.1 * (((i : ℝ) + 1) * p.1 ^ i) * t p.2 : ℝ) : ℂ) *
              (if σ = 0 then gradMode m 0 G 1 1 p else -gradMode m 0 G 0 1 p))
            + ∫ p in Set.Icc 0 R ×ˢ Set.Icc z₁ z₂, ((p.1 * p.1 ^ i * t p.2 : ℝ) : ℂ) *
              gradMode m 0 G (if σ = 0 then 0 else 1) 0 p

/-- The proposition that, for a local field of second order `(v, G, H)`, the modes of `v` and `G`
times the line weight are integrable on a cell. That is,
`K.lineWeight p.1 * modeVec m n v p.1 p.2 a` and `K.lineWeight p.1 * gradMode m n G a b p` are
integrable on `K.rect` for a valid cell box `K`, where the line weight is `r` on a cell that touches
the axis and `1` otherwise. `LocalModeStripIntegrableStatement`, `LocalModeRectIntegrableStatement`
and `LocalAxisModeIntegrableStatement` are the variants on `[0, R] × [z₁, z₂]`, on the box of a
layout, and with the weight `r`. -/
def LocalModeIntegrableStatement : Prop :=
  ∀ (m : ℕ) (v : Space → Space) (G : Space → (Space →L[ℝ] Space))
    (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)), IsLocalSecondOrderField v G H →
    ∀ K : CellBox, IsCellBox K → ∀ (n : ℤ) (a : Fin 3),
      IntegrableOn (fun p : ℝ × ℝ => (K.lineWeight p.1 : ℂ) * modeVec m n v p.1 p.2 a) K.rect ∧
      ∀ b : Fin 3, IntegrableOn (fun p : ℝ × ℝ => (K.lineWeight p.1 : ℂ) * gradMode m n G a b p) K.rect

/-- The proposition that the modes of the angular column of `G` are given by the modes of `v`, for a
local field of second order `(v, G, H)`. Write `g a = gradMode m n G a 1 p`,
`w a = modeVec m n v p.1 p.2 a` and `k = azimuth m n`. Then `p.1 * g 0 = k * Complex.I * w 0 - w 1`,
`p.1 * g 1 = k * Complex.I * w 1 + w 0` and `p.1 * g 2 = k * Complex.I * w 2` for almost every `p`
with `0 < p.1`. -/
def LocalAngularModeStatement : Prop :=
  ∀ (m : ℕ) (v : Space → Space) (G : Space → (Space →L[ℝ] Space))
    (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)), IsLocalSecondOrderField v G H →
    ∀ n : ℤ, ∀ᵐ p : ℝ × ℝ ∂volume, 0 < p.1 →
      (p.1 : ℂ) * gradMode m n G 0 1 p =
          ((azimuth m n : ℂ) * Complex.I) * modeVec m n v p.1 p.2 0 - modeVec m n v p.1 p.2 1 ∧
      (p.1 : ℂ) * gradMode m n G 1 1 p =
          ((azimuth m n : ℂ) * Complex.I) * modeVec m n v p.1 p.2 1 + modeVec m n v p.1 p.2 0 ∧
      (p.1 : ℂ) * gradMode m n G 2 1 p = ((azimuth m n : ℂ) * Complex.I) * modeVec m n v p.1 p.2 2

/-- The proposition that the modes of a local field of second order `(v, G, H)` have weak
derivatives in `r` and in `z` given by the modes of `G` and `H`. Against smooth `ψ` with compact
support in `r > 0`, `modeVec m n v p.1 p.2 a` has the weak derivatives `gradMode m n G a 0` in `r`
and `gradMode m n G a 2` in `z`. In the same sense `modeThird m n H a 0 2` is the weak derivative in
`r` of `gradMode m n G a 2` and in `z` of `gradMode m n G a 0`. -/
def LocalModeWeakIdentityStatement : Prop :=
  ∀ (m : ℕ) (v : Space → Space) (G : Space → (Space →L[ℝ] Space))
    (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)), IsLocalSecondOrderField v G H →
    ∀ (n : ℤ) (a : Fin 3) (ψ : ℝ × ℝ → ℝ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ → (∀ p ∈ tsupport ψ, 0 < p.1) →
      (∫ p, ((fderiv ℝ ψ p (1, 0) : ℝ) : ℂ) * modeVec m n v p.1 p.2 a = -∫ p, (ψ p : ℂ) * gradMode m n G a 0 p) ∧
      (∫ p, ((fderiv ℝ ψ p (0, 1) : ℝ) : ℂ) * modeVec m n v p.1 p.2 a = -∫ p, (ψ p : ℂ) * gradMode m n G a 2 p) ∧
      (∫ p, ((fderiv ℝ ψ p (1, 0) : ℝ) : ℂ) * gradMode m n G a 2 p =
        -∫ p, (ψ p : ℂ) * modeThird m n H a 0 2 p) ∧
      (∫ p, ((fderiv ℝ ψ p (0, 1) : ℝ) : ℂ) * gradMode m n G a 0 p =
        -∫ p, (ψ p : ℂ) * modeThird m n H a 0 2 p)

def LocalModeStripIntegrableStatement : Prop :=
  ∀ (m : ℕ) (v : Space → Space) (G : Space → (Space →L[ℝ] Space))
    (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)), IsLocalSecondOrderField v G H →
    ∀ (n : ℤ) (R z₁ z₂ : ℝ),
      (∀ a, IntegrableOn (fun p : ℝ × ℝ => modeVec m n v p.1 p.2 a) (Icc 0 R ×ˢ Icc z₁ z₂)) ∧
        ∀ a b, IntegrableOn (gradMode m n G a b) (Icc 0 R ×ˢ Icc z₁ z₂)

/-- The proposition that, for the mode `n = 0` of a local field of second order, the fluxes through
the faces of the cylinder `[0, R] × [z₁, z₂]` add up to zero. The flux through the side `r = R` is
`R` times a `radialStripMoment` of the radial velocity mode, and the fluxes through the top and the
bottom are values of `heightStripMoment` for the axial velocity mode with the weight `r`.
`LocalStripTraceStatement`, `LocalRadialFluxStatement` and `LocalAxisFluxStatement` are the
companion identities for the traces on the surfaces `r = const`. -/
def LocalCylinderFluxStatement : Prop :=
  ∀ (m : ℕ) (v : Space → Space) (G : Space → (Space →L[ℝ] Space))
    (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)), IsLocalSecondOrderField v G H →
    ∀ (R o z₁ z₂ : ℝ), 0 < R → 0 ≤ o → o ≠ R → z₁ < z₂ →
      (R : ℂ) * radialStripMoment R o z₁ z₂ (fun p => modeVec m 0 v p.1 p.2 0) (gradMode m 0 G 0 0)
          (fun _ => 1)
        + heightStripMoment z₂ z₁ 0 R (fun r => r) (fun p => modeVec m 0 v p.1 p.2 2) (gradMode m 0 G 2 2)
          (fun _ => 1)
        - heightStripMoment z₁ z₂ 0 R (fun r => r) (fun p => modeVec m 0 v p.1 p.2 2) (gradMode m 0 G 2 2)
          (fun _ => 1) = 0

def LocalSideHeightPartsStatement : Prop :=
  ∀ {k N : ℕ} (c : FracCellData k N) (x : FieldTuple k), IsLocalAdmissible x →
    ∀ (L : CellLayout), L.order = c.order → ∀ (K : CellBox), IsCellBox K → ∀ (n : ℤ) (a : Fin 3),
      IntegrableOn (fun p => (K.lineWeight p.1 : ℂ) * L.velMode n x a p) K.rect ∧
      IntegrableOn (fun p => (K.lineWeight p.1 : ℂ) * L.gradModeOf n x a 2 p) K.rect ∧
      ∀ (s φ φ' : ℝ → ℝ), Continuous s → Continuous φ' → (∀ z, HasDerivAt φ (φ' z) z) →
        φ K.z₁ = 0 → φ K.z₂ = 0 →
        ∫ p in K.rect, ((K.lineWeight p.1 : ℂ) * L.velMode n x a p * ((s p.1 * φ' p.2 : ℝ) : ℂ)
          + (K.lineWeight p.1 : ℂ) * L.gradModeOf n x a 2 p * ((s p.1 * φ p.2 : ℝ) : ℂ)) = 0

end LocalField

end CertCell

end Breakdown

/-! ### Lemmas shared by several modules -/

namespace Breakdown.CertCell.LocalField

section

open MeasureTheory
open scoped ContDiff

/-- For a local second-order field `(v, G, H)` (`IsLocalSecondOrderField v G H`) and each `j`, the
field `y ↦ H y (unitVector j)` of linear maps is locally integrable on `ℝ³`. Each column
`y ↦ H y (unitVector j) (unitVector i)` is square integrable. -/
theorem locSecondCol {v : Space → Space} {G : Space → (Space →L[ℝ] Space)}
    {H : Space → (Space →L[ℝ] Space →L[ℝ] Space)} (hs : IsLocalSecondOrderField v G H) (j : Fin 3) :
    LocallyIntegrable (fun y => H y (unitVector j)) volume :=
  loc_of_cols (hs.measurable_second.apply_continuousLinearMap (unitVector j)) fun i =>
    (memLp_col2 hs.measurable_second hs.second_two j i).locallyIntegrable (by norm_num)

/-- For a local second-order field `(v, G, H)` (`IsLocalSecondOrderField v G H`), the field `G` of
linear maps is locally integrable on `ℝ³`. Each column `y ↦ G y (unitVector j)` is square
integrable. -/
theorem locGrad {v : Space → Space} {G : Space → (Space →L[ℝ] Space)}
    {H : Space → (Space →L[ℝ] Space →L[ℝ] Space)} (hs : IsLocalSecondOrderField v G H) :
    LocallyIntegrable G volume :=
  loc_of_cols hs.measurable_gradient fun j =>
    (SteadyCert.memLp_col hs.measurable_gradient hs.gradient_two j).locallyIntegrable (by norm_num)

end

section

open MeasureTheory
open scoped ContDiff

/-- For a local second-order field `(v, G, H)` (`IsLocalSecondOrderField v G H`), the field `H` of
bilinear maps is locally integrable on `ℝ³`, because each `y ↦ H y (unitVector j)` is. -/
theorem locSecond {v : Space → Space} {G : Space → (Space →L[ℝ] Space)}
    {H : Space → (Space →L[ℝ] Space →L[ℝ] Space)} (hs : IsLocalSecondOrderField v G H) :
    LocallyIntegrable H volume :=
  loc_of_cols hs.measurable_second (locSecondCol hs)

/-- For a local second-order field `(v, G, H)`, every smooth `φ : ℝ³ → ℝ` with compact support and
every `j`, `∫ y, fderiv ℝ φ y (unitVector j) • G y = -∫ y, φ y • H y (unitVector j)`, an
identity of continuous linear maps of `ℝ³`. Applied to a basis vector it is the weak second
derivative of the field, and every vector is a combination of basis vectors. -/
theorem weakGradOp {v : Space → Space} {G : Space → (Space →L[ℝ] Space)}
    {H : Space → (Space →L[ℝ] Space →L[ℝ] Space)} (hs : IsLocalSecondOrderField v G H) :
    ∀ φ : Space → ℝ, SteadyCert.IsTestScalar φ → ∀ j : Fin 3,
      ∫ y, fderiv ℝ φ y (Breakdown.unitVector j) • G y = -∫ y, φ y • H y (Breakdown.unitVector j) := by
  intro φ hφ j
  have hd : Continuous (fun y => fderiv ℝ φ y (Breakdown.unitVector j)) :=
    (hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have i1 : Integrable (fun y => fderiv ℝ φ y (Breakdown.unitVector j) • G y) volume :=
    (locGrad hs).integrable_smul_left_of_hasCompactSupport hd (hφ.2.fderiv_apply (𝕜 := ℝ) _)
  have i2 : Integrable (fun y => φ y • H y (Breakdown.unitVector j)) volume :=
    (locSecondCol hs j).integrable_smul_left_of_hasCompactSupport hφ.1.continuous hφ.2
  have key : ∀ i, (∫ y, fderiv ℝ φ y (Breakdown.unitVector j) • G y) (Breakdown.unitVector i) =
      (-∫ y, φ y • H y (Breakdown.unitVector j)) (Breakdown.unitVector i) := by
    intro i
    rw [neg_apply, ContinuousLinearMap.integral_apply i1,
      ContinuousLinearMap.integral_apply i2]
    simpa using hs.weak_second φ hφ i j
  refine ContinuousLinearMap.ext fun u => ?_
  rw [vec_expand u]
  simp only [map_sum, map_smul, key]

end

end Breakdown.CertCell.LocalField
