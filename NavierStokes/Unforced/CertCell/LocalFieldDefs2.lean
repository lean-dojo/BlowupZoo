/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.LocalFieldDefs
public import NavierStokes.Unforced.FracCell.StrainFaceDefs
public import NavierStokes.Unforced.FracCell.StrainFaceFaceTraceFree
public import NavierStokes.Unforced.FracCell.StrainFaceHeightNormal
public import NavierStokes.Unforced.FracCell.StrainFaceRadialTangent
public import NavierStokes.Unforced.FracCell.StrainFaceRadialTurn
public import NavierStokes.Unforced.FracCell.StAngularHeightMode
public import NavierStokes.Unforced.FracCell.StCornerModesOpen
public import NavierStokes.Unforced.FracCell.EnergyRadialParts
public import NavierStokes.Unforced.FracCell.EnergyHeightParts
public import NavierStokes.Unforced.FracCell.StEnergyProof
public import PDE.Analysis.Scalar.Definitions

/-!
# Statements on the faces and on the energy of a cell, for local fields of second order

Three facts link the true data of a cell to the field: face moments of the gradient are linear in
the data, the data represent the field, and the energy form on the data is the energy of the modes.
They are stated here as `Breakdown.CertCell.LocalField.LocalStrainFaceStatement` and
`LocalRepresentsStatement`, for local fields of second order, and `LocalEnergyValueStatement`, for
mode data. None is proved here: `NavierStokes.Unforced.CertCell.LocalStrainFace` proves the first
two, and `NavierStokes.Unforced.CertCell.LocalEnergyValue` the third from the three component
statements.

## Motivation

The bound for one cell is a statement about a finite vector, the true data of a field in the
cell. Three facts connect the vector with the field: the moments of the gradient on the faces
of the cell are linear in the true data, the true data represent the field, and the energy
form of the cell, evaluated on the data, equals the energies of the modes. This module states
them for fields without the class symmetry. It continues
`NavierStokes.Unforced.CertCell.LocalFieldDefs` and serves the cell calculus of the cell layer
(question `unforced`).

## The idea

A cell layout `L` assigns to a field tuple `x` the vector `L.trueData x`: coefficients of the
modes of the velocity and of the gradient in a basis of polynomials on the box, and moments on
segments of the faces. The moment of a mode `F` on a face is written as an integral over the
cell. If `dF` is the weak derivative of `F` across the face `r = c`, and `o` is the opposite
face, then the integral of `((1/(c - o)) F + ((r - o)/(c - o)) dF) t(z)` over the cell is the
moment of the trace of `F` on `r = c` against `t` (`radialFaceMoment`, and `heightFaceMoment`
for the faces `z = const`). The first group of propositions says that the face moments of the
gradient modes are values of explicit rows on the true data. Derivatives along a face are
moved to the test polynomial and leave corner terms; the angular derivative is replaced by
the modes of the velocity; the vanishing trace gives one diagonal entry from the other two.
The second group is abstract. `IsModeData m K B I F T u` says that a vector `u` holds the
coefficients and the face moments of complex functions `F n a b` with derivatives `T n a b c`.
For such data the quadratic forms of the cell, evaluated at `u`, are the radial, height and
angular energies of linear combinations of `F` and `T`.

## Main results

The declarations listed are definitions: propositions, one structure and two auxiliary
definitions. The module proves none of the propositions.

* **definition** `Breakdown.CertCell.LocalField.LocalStrainFaceStatement`: for a cell layout,
  a locally admissible tuple `x`, a resolved mode `n`, a face `e`, entries `a`, `b` and a
  degree `l ≤ L.degSide`, the strain moment on the face is the row applied to the true data:
  `L.strainFaceValue n x e a b l = ∑ d, L.strainFaceRow n e a b l d * L.trueData x d`. The
  inner radial face is excluded when the box touches the axis.
* **definition** `Breakdown.CertCell.LocalField.LocalRepresentsStatement`: the true data of a
  locally admissible tuple represent its velocity, gradient and second derivative in the sense
  of `Represents`.
* **definition** `Breakdown.CertCell.LocalField.RadialTracePair`: for functions `F`, `dF` on
  a box, `F` and `r dF` are integrable (and `dF` if `r₁ ≠ 0`), and for `ψ` of class `C¹` and
  `t` continuous the integral of `dF ψ(r) t(z) + F ψ'(r) t(z)` over the box is `ψ(r₂)` times
  the moment on the outer face minus `ψ(r₁)` times the moment on the inner face. On a box that
  touches the axis `ψ(0) = 0` is required.
* **definition** `Breakdown.CertCell.LocalField.IsModeData`: seven clauses for `F`, `T` and a
  vector `u`: the strain slots of `u` are the coefficients of `F`, the face rows give the face
  moments, `(F n a b, T n a b 0)` is a radial trace pair, `(F n a b, T n a b 2)` is a height
  weak pair, `F` times the line weight is integrable, and `r T n a b 1` is the combination
  `angularComb` of the `F n a' b'` almost everywhere.
* **definition** `Breakdown.CertCell.LocalField.modeSum`: the combination
  `∑ a b, C a b * F a b p` of the nine entries with complex coefficients `C`.
* **definition** `Breakdown.CertCell.LocalField.LocalEnergyValueStatement`: for mode data `u`
  and weights `ew`, `vw` on the modes, the value of `energyForm K B I m ew vw 0` at `u` is the
  sum over the modes of `ew n` times the radial, height and angular energies of the nine
  entries plus `vw n` times the same energies of the three curl combinations.
  `LocalComponentRadialStatement`, `LocalComponentHeightStatement` and
  `LocalComponentAngularStatement` state the three parts for one combination `C`.
* **definition** `Breakdown.CertCell.LocalField.LocalModeDataPairStatement`: if `u₁` and `u₂`
  represent two local fields of second order, then `u₁ + i u₂` is mode data for the functions
  `gradMode m n G₁ a b + i gradMode m n G₂ a b` and the matching sums of second modes.
* **definition** `Breakdown.CertCell.LocalField.EnergyAeCongrStatement`: the radial, height
  and angular energies of a box do not change when `F` and `dF` are changed on a null set of
  the rectangle.

There are 19 further propositions: the evaluation of side rows, the four identities for
tangential, normal and angular derivatives on faces, the vanishing trace on faces, and the
integrability and weak derivative facts that their proofs use.

## Relations

The module imports `NavierStokes.Unforced.CertCell.LocalFieldDefs` and the definitions of face
moments, energies and forms of `FracCell` (`NavierStokes.Unforced.FracCell.StrainFaceDefs`,
`NavierStokes.Unforced.FracCell.EnergyRadialParts`,
`NavierStokes.Unforced.FracCell.EnergyHeightParts`). The propositions are proved in the modules
`LocalFace*` and `LocalComponent*` of this folder and in
`NavierStokes.Unforced.CertCell.LocalStrainFace`,
`NavierStokes.Unforced.CertCell.LocalRadialTrace`,
`NavierStokes.Unforced.CertCell.LocalHeightWeak`,
`NavierStokes.Unforced.CertCell.LocalAngularFrame`,
`NavierStokes.Unforced.CertCell.LocalModeDataPair`,
`NavierStokes.Unforced.CertCell.LocalEnergyValue` and
`NavierStokes.Unforced.CertCell.EnergyAeCongr`.
`NavierStokes.Unforced.CertCell.HarmonicEnergyValue` uses the end statements for the harmonics
in time of a periodic field.

## What stays open

The module only states propositions. The modules named under Relations prove them.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff
open MeasureTheory Matrix Set

noncomputable section

namespace Breakdown

namespace CertCell

namespace LocalField

open SteadyCert CellCert CellCert.Assembly CellCert.CellAnalysis CellCert.CellFormula CellCert.CellEnergy

def LocalSideVelocityEvalStatement : Prop :=
  ∀ {k N : ℕ} (c : FracCellData k N) (K : CellBox) (S : CellScalars) (B : CellBases) (L : CellLayout),
    IsCellLayout c K S B L → ∀ x : FieldTuple k, IsLocalAdmissible x →
      ∀ (n : L.modes) (e : Fin 4) (a : Fin 3) (f : ℝ → ℝ), (e.val = 0 → K.r₁ ≠ 0) → IsPolyFn (L.degSide + 1) f →
        ∑ d, L.sideVelocityRow n e a f d * L.trueData x d = L.sideVelocityValue n x e a f

def LocalSideGradientEvalStatement : Prop :=
  ∀ {k N : ℕ} (c : FracCellData k N) (K : CellBox) (S : CellScalars) (B : CellBases) (L : CellLayout),
    IsCellLayout c K S B L → ∀ x : FieldTuple k, IsLocalAdmissible x →
      ∀ (n : L.modes) (e : Fin 4) (a : Fin 3) (t : ℝ → ℝ), (e.val = 0 → K.r₁ ≠ 0) → IsPolyFn L.degSide t →
        ∑ d, L.sideGradientRow n e a t d * L.trueData x d = L.sideGradientValue n x e a t

def LocalRadialTangentStatement : Prop :=
  ∀ {k N : ℕ} (c : FracCellData k N) (K : CellBox) (S : CellScalars) (B : CellBases) (L : CellLayout),
    IsCellLayout c K S B L → ∀ x : FieldTuple k, IsLocalAdmissible x →
      ∀ (n : ℤ) (e : Fin 4) (a : Fin 3) (t : ℝ → ℝ), e.val < 2 → (e.val = 0 → K.r₁ ≠ 0) → IsPolyFun t →
        radialFaceMoment L.box (L.gradModeOf n x a 2) (L.secondModeOf n x a 2 0) (CellLayout.sideRadialIndex e) t =
          ((t L.box.z₂ : ℝ) : ℂ) * L.cornerValue n x (CellLayout.sideRadialIndex e) 1 a
            - ((t L.box.z₁ : ℝ) : ℂ) * L.cornerValue n x (CellLayout.sideRadialIndex e) 0 a
            - L.sideVelocityValue n x e a (deriv t)

def LocalRadialTurnStatement : Prop :=
  ∀ {k N : ℕ} (c : FracCellData k N) (K : CellBox) (S : CellScalars) (B : CellBases) (L : CellLayout),
    IsCellLayout c K S B L → ∀ x : FieldTuple k, IsLocalAdmissible x →
      ∀ (n : ℤ) (e : Fin 4) (a : Fin 3) (t : ℝ → ℝ), e.val < 2 → (e.val = 0 → K.r₁ ≠ 0) → IsPolyFun t →
        radialFaceMoment L.box (L.gradModeOf n x a 1) (L.secondModeOf n x a 1 0) (CellLayout.sideRadialIndex e) t =
          ((1 / L.sideRadius e : ℝ) : ℂ) * L.turnValue n x e a t

def LocalHeightNormalStatement : Prop :=
  ∀ {k N : ℕ} (c : FracCellData k N) (K : CellBox) (S : CellScalars) (B : CellBases) (L : CellLayout),
    IsCellLayout c K S B L → ∀ x : FieldTuple k, IsLocalAdmissible x →
      ∀ (n : ℤ) (e : Fin 4) (a : Fin 3) (t : ℝ → ℝ), 2 ≤ e.val → IsPolyFun t →
        heightFaceMoment L.box (L.gradModeOf n x a 0) (L.secondModeOf n x a 0 2) (CellLayout.sideHeightIndex e) t =
          ((L.box.r₂ * t L.box.r₂ : ℝ) : ℂ) * L.cornerValue n x 1 (CellLayout.sideHeightIndex e) a
            - ((L.box.r₁ * t L.box.r₁ : ℝ) : ℂ) * L.cornerValue n x 0 (CellLayout.sideHeightIndex e) a
            - L.sideVelocityValue n x e a (deriv (fun r => r * t r))

def LocalHeightTurnStatement : Prop :=
  ∀ {k N : ℕ} (c : FracCellData k N) (K : CellBox) (S : CellScalars) (B : CellBases) (L : CellLayout),
    IsCellLayout c K S B L → ∀ x : FieldTuple k, IsLocalAdmissible x →
      ∀ (n : ℤ) (e : Fin 4) (a : Fin 3) (t : ℝ → ℝ), 2 ≤ e.val → IsPolyFun t →
        heightFaceMoment L.box (L.gradModeOf n x a 1) (L.secondModeOf n x a 1 2) (CellLayout.sideHeightIndex e) t =
          L.turnValue n x e a t

def LocalFaceTraceFreeStatement : Prop :=
  ∀ {k N : ℕ} (c : FracCellData k N) (K : CellBox) (S : CellScalars) (B : CellBases) (L : CellLayout),
    IsCellLayout c K S B L → ∀ x : FieldTuple k, IsLocalAdmissible x →
      ∀ (n : ℤ) (i : Fin 2) (t : ℝ → ℝ), IsPolyFun t → (i = 0 → K.r₁ ≠ 0) →
        radialFaceMoment L.box (L.gradModeOf n x 0 0) (L.secondModeOf n x 0 0 0) i t
            + radialFaceMoment L.box (L.gradModeOf n x 1 1) (L.secondModeOf n x 1 1 0) i t
            + radialFaceMoment L.box (L.gradModeOf n x 2 2) (L.secondModeOf n x 2 2 0) i t = 0 ∧
          heightFaceMoment L.box (L.gradModeOf n x 0 0) (L.secondModeOf n x 0 0 2) i t
            + heightFaceMoment L.box (L.gradModeOf n x 1 1) (L.secondModeOf n x 1 1 2) i t
            + heightFaceMoment L.box (L.gradModeOf n x 2 2) (L.secondModeOf n x 2 2 2) i t = 0

def LocalSideStripIntegrableStatement : Prop :=
  ∀ {k N : ℕ} (c : FracCellData k N) (K : CellBox) (S : CellScalars) (B : CellBases) (L : CellLayout),
    IsCellLayout c K S B L → ∀ x : FieldTuple k, IsLocalAdmissible x →
      ∀ (n : ℤ) (e : Fin 4) (a : Fin 3), (e.val = 0 → K.r₁ ≠ 0) →
        (e.val < 2 →
          IntegrableOn (fun p : ℝ × ℝ => (((1 / (faceLevel L e - L.sideOther e) : ℝ)) : ℂ) * L.velMode n x a p
              + (((p.1 - L.sideOther e) / (faceLevel L e - L.sideOther e) : ℝ) : ℂ) * L.gradModeOf n x a 0 p)
            (Set.Icc (min (faceLevel L e) (L.sideOther e)) (max (faceLevel L e) (L.sideOther e)) ×ˢ
              Set.Icc L.box.z₁ L.box.z₂) ∧
          IntegrableOn (fun p : ℝ × ℝ => (((1 / (faceLevel L e - L.sideOther e) : ℝ)) : ℂ) * L.gradModeOf n x a 0 p
              + (((p.1 - L.sideOther e) / (faceLevel L e - L.sideOther e) : ℝ) : ℂ) * L.secondModeOf n x a 0 0 p)
            (Set.Icc (min (faceLevel L e) (L.sideOther e)) (max (faceLevel L e) (L.sideOther e)) ×ˢ
              Set.Icc L.box.z₁ L.box.z₂)) ∧
        (2 ≤ e.val →
          IntegrableOn (fun p : ℝ × ℝ => ((((1 / (faceLevel L e - L.sideOther e) : ℝ)) : ℂ) * L.velMode n x a p
              + (((p.2 - L.sideOther e) / (faceLevel L e - L.sideOther e) : ℝ) : ℂ) * L.gradModeOf n x a 2 p)
              * ((1 : ℝ) : ℂ))
            (Set.Icc L.box.r₁ L.box.r₂ ×ˢ
              Set.Icc (min (faceLevel L e) (L.sideOther e)) (max (faceLevel L e) (L.sideOther e))) ∧
          IntegrableOn (fun p : ℝ × ℝ => ((((1 / (faceLevel L e - L.sideOther e) : ℝ)) : ℂ) * L.gradModeOf n x a 2 p
              + (((p.2 - L.sideOther e) / (faceLevel L e - L.sideOther e) : ℝ) : ℂ) * L.secondModeOf n x a 2 2 p)
              * ((p.1 : ℝ) : ℂ))
            (Set.Icc L.box.r₁ L.box.r₂ ×ˢ
              Set.Icc (min (faceLevel L e) (L.sideOther e)) (max (faceLevel L e) (L.sideOther e))))

/-- The proposition that the strain moments on the faces of a cell are rows applied to the true
data. That is, `L.strainFaceValue n x e a b l = ∑ d, L.strainFaceRow n e a b l d * L.trueData x d`
for a cell layout `L`, a locally admissible tuple `x`, a mode `n : L.modes`, a face `e`, entries
`a`, `b` and a degree `l ≤ L.degSide`. The inner radial face `e.val = 0` is excluded when the box
touches the axis, that is when `K.r₁ = 0`. -/
def LocalStrainFaceStatement : Prop :=
  ∀ {k N : ℕ} (c : FracCellData k N) (K : CellBox) (S : CellScalars) (B : CellBases) (L : CellLayout),
    IsCellLayout c K S B L → ∀ x : FieldTuple k, IsLocalAdmissible x →
      ∀ (n : L.modes) (e : Fin 4) (a b : Fin 3) (l : ℕ), l ≤ L.degSide → (e.val = 0 → K.r₁ ≠ 0) →
        L.strainFaceValue n x e a b l = ∑ d, L.strainFaceRow n e a b l d * L.trueData x d

def LocalRadialMixedWeakStatement : Prop :=
  ∀ (K : CellBox), IsCellBox K → ∀ (m : ℕ) (v : Space → Space) (G : Space → (Space →L[ℝ] Space))
    (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)), IsLocalSecondOrderField v G H → ∀ (n : ℤ) (a : Fin 3),
      ∀ ψ : ℝ → ℝ, ContDiff ℝ 1 ψ → ψ K.r₁ = 0 → ψ K.r₂ = 0 → ∀ t : ℝ → ℝ, Continuous t →
        ∫ p in K.rect, (((deriv ψ p.1 : ℝ) : ℂ) * gradMode m n G a 2 p + ((ψ p.1 : ℝ) : ℂ) * modeThird m n H a 0 2 p)
          * ((t p.2 : ℝ) : ℂ) = 0

def LocalModeHeightAxisStatement : Prop :=
  ∀ (m : ℕ) (v : Space → Space) (G : Space → (Space →L[ℝ] Space))
    (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)), IsLocalSecondOrderField v G H →
    ∀ (n : ℤ) (a : Fin 3) (R Z : ℝ), IntegrableOn (gradMode m n G a 2) (Set.Icc 0 R ×ˢ Set.Icc (-Z) Z)

def LocalAngularHeightModeStatement : Prop :=
  ∀ (m : ℕ) (v : Space → Space) (G : Space → (Space →L[ℝ] Space))
    (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)), IsLocalSecondOrderField v G H →
    ∀ n : ℤ, ∀ᵐ p : ℝ × ℝ ∂volume, 0 < p.1 →
      (p.1 : ℂ) * modeThird m n H 0 1 2 p =
          ((azimuth m n : ℂ) * Complex.I) * gradMode m n G 0 2 p - gradMode m n G 1 2 p ∧
      (p.1 : ℂ) * modeThird m n H 1 1 2 p =
          ((azimuth m n : ℂ) * Complex.I) * gradMode m n G 1 2 p + gradMode m n G 0 2 p ∧
      (p.1 : ℂ) * modeThird m n H 2 1 2 p = ((azimuth m n : ℂ) * Complex.I) * gradMode m n G 2 2 p

def LocalModeThirdSwapStatement : Prop :=
  ∀ (m : ℕ) (v : Space → Space) (G : Space → (Space →L[ℝ] Space))
    (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)), IsLocalSecondOrderField v G H →
    ∀ (n : ℤ) (a : Fin 3), ∀ᵐ p : ℝ × ℝ ∂volume, 0 < p.1 → modeThird m n H a 2 0 p = modeThird m n H a 0 2 p

def LocalRadialStripIbpStatement : Prop :=
  ∀ (m : ℕ) (v : Space → Space) (G : Space → (Space →L[ℝ] Space))
    (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)), IsLocalSecondOrderField v G H →
    ∀ K : CellBox, IsCellBox K → ∀ (n : ℤ) (a : Fin 3) (c o : ℝ),
      ((c = K.r₁ ∧ o = K.r₂ ∧ K.r₁ ≠ 0) ∨ (c = K.r₂ ∧ o = K.r₁)) →
      IntegrableOn (fun p : ℝ × ℝ => ((1 / (c - o) : ℝ) : ℂ) * modeVec m n v p.1 p.2 a
          + (((p.1 - o) / (c - o) : ℝ) : ℂ) * gradMode m n G a 0 p) K.rect ∧
        IntegrableOn (fun p : ℝ × ℝ => ((1 / (c - o) : ℝ) : ℂ) * gradMode m n G a 2 p
          + (((p.1 - o) / (c - o) : ℝ) : ℂ) * modeThird m n H a 0 2 p) K.rect ∧
        ∀ h : ℝ → ℝ, ContDiff ℝ ∞ h → h K.z₁ = 0 → h K.z₂ = 0 →
          ∫ p in K.rect,
            ((((1 / (c - o) : ℝ) : ℂ) * modeVec m n v p.1 p.2 a
                + (((p.1 - o) / (c - o) : ℝ) : ℂ) * gradMode m n G a 0 p) * ((deriv h p.2 : ℝ) : ℂ)
              + (((1 / (c - o) : ℝ) : ℂ) * gradMode m n G a 2 p
                + (((p.1 - o) / (c - o) : ℝ) : ℂ) * modeThird m n H a 0 2 p) * ((h p.2 : ℝ) : ℂ)) = 0

def LocalGradModeAxisStatement : Prop :=
  ∀ (m : ℕ) (v : Space → Space) (G : Space → (Space →L[ℝ] Space))
    (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)), IsLocalSecondOrderField v G H →
    ∀ (n : ℤ) (a b : Fin 3) (R Z : ℝ), IntegrableOn (gradMode m n G a b) (Set.Icc 0 R ×ˢ Set.Icc (-Z) Z)

def LocalTurnRadialWeakStatement : Prop :=
  ∀ (K : CellBox), IsCellBox K → ∀ (m : ℕ) (v : Space → Space) (G : Space → (Space →L[ℝ] Space))
    (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)), IsLocalSecondOrderField v G H → ∀ (n : ℤ) (a : Fin 3),
      IntegrableOn (fun p : ℝ × ℝ => gradMode m n G a 1 p) K.rect ∧
      IntegrableOn (fun p : ℝ × ℝ => (K.lineWeight p.1 : ℂ) * modeThird m n H a 1 0 p) K.rect ∧
      ∀ ψ : ℝ → ℝ, ContDiff ℝ 1 ψ → ψ K.r₁ = 0 → ψ K.r₂ = 0 → ∀ t : ℝ → ℝ, Continuous t →
        ∫ p in K.rect, (((deriv ψ p.1 : ℝ) : ℂ) * gradMode m n G a 1 p
          + ((ψ p.1 : ℝ) : ℂ) * modeThird m n H a 1 0 p) * ((t p.2 : ℝ) : ℂ) = 0

def LocalTurnSecondStatement : Prop :=
  ∀ (m : ℕ) (v : Space → Space) (G : Space → (Space →L[ℝ] Space))
    (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)), IsLocalSecondOrderField v G H →
    ∀ n : ℤ, ∀ᵐ p : ℝ × ℝ ∂volume, 0 < p.1 →
      (p.1 : ℂ) * modeThird m n H 0 1 0 p =
          ((azimuth m n : ℂ) * Complex.I) * gradMode m n G 0 0 p - gradMode m n G 1 0 p - gradMode m n G 0 1 p ∧
      (p.1 : ℂ) * modeThird m n H 1 1 0 p =
          ((azimuth m n : ℂ) * Complex.I) * gradMode m n G 1 0 p + gradMode m n G 0 0 p - gradMode m n G 1 1 p ∧
      (p.1 : ℂ) * modeThird m n H 2 1 0 p =
          ((azimuth m n : ℂ) * Complex.I) * gradMode m n G 2 0 p - gradMode m n G 2 1 p

def LocalRadialTraceStatement : Prop :=
  ∀ (K : CellBox), IsCellBox K → ∀ (m : ℕ) (v : Space → Space) (G : Space → (Space →L[ℝ] Space))
    (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)), IsLocalSecondOrderField v G H → ∀ (n : ℤ) (a b : Fin 3),
      IntegrableOn (gradMode m n G a b) K.rect ∧
      IntegrableOn (fun p => (p.1 : ℂ) * radialGradMode m n H a b p) K.rect ∧
      (K.r₁ ≠ 0 → IntegrableOn (radialGradMode m n H a b) K.rect) ∧
      ∀ (ψ t : ℝ → ℝ), ContDiff ℝ 1 ψ → Continuous t → (K.r₁ ≠ 0 ∨ ψ 0 = 0) →
        ∫ p in K.rect, (radialGradMode m n H a b p * ((ψ p.1 * t p.2 : ℝ) : ℂ)
            + gradMode m n G a b p * ((deriv ψ p.1 * t p.2 : ℝ) : ℂ)) =
          ((ψ K.r₂ : ℝ) : ℂ) * radialFaceMoment K (gradMode m n G a b) (radialGradMode m n H a b) 1 t
            - ((ψ K.r₁ : ℝ) : ℂ) * radialFaceMoment K (gradMode m n G a b) (radialGradMode m n H a b) 0 t

def LocalHeightModeWeakStatement : Prop :=
  ∀ (m : ℕ) (v : Space → Space) (G : Space → (Space →L[ℝ] Space))
    (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)), IsLocalSecondOrderField v G H →
    ∀ K : CellBox, IsCellBox K → ∀ (n : ℤ) (a b : Fin 3),
      HeightWeakPair K (gradMode m n G a b) (heightGradMode m n H a b)

def LocalAngularFrameStatement : Prop :=
  ∀ (m : ℕ) (v : Space → Space) (G : Space → (Space →L[ℝ] Space))
    (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)), IsLocalSecondOrderField v G H →
    ∀ K : CellBox, IsCellBox K → ∀ (n : ℤ) (a b : Fin 3),
      ∀ᵐ p ∂(volume.restrict K.rect),
        angularGradMode m n H a b p =
          ∑ a' : Fin 3, ∑ b' : Fin 3, angularComb (azimuth m n) a b a' b' * gradMode m n G a' b' p

/-- The proposition that the true data of a locally admissible tuple represent its velocity,
gradient and second derivative in the sense of `Represents`. That is, `Represents K B (layoutIndex
L) c.order x.1 x.2.1 x.2.2.1 (L.trueData x)` for every cell layout `L` with `IsCellLayout c K S B L`
and every `x` with `IsLocalAdmissible x`. -/
def LocalRepresentsStatement : Prop :=
  ∀ {k N : ℕ} (c : FracCellData k N) (K : CellBox) (S : CellScalars) (B : CellBases) (L : CellLayout),
    IsCellLayout c K S B L → ∀ x : FieldTuple k, IsLocalAdmissible x →
      Represents K B (layoutIndex L) c.order x.1 x.2.1 x.2.2.1 (L.trueData x)

/-- A radial trace pair on the box `K`: `dF` is the derivative of `F` in `r` in a weak sense, with
moments on the two radial faces. `F` and `p.1 * dF p` are integrable on `K.rect`, and so is `dF` if
`K.r₁ ≠ 0`. For `ψ` of class `C¹` and continuous `t`, with `ψ 0 = 0` if `K.r₁ = 0`, the integral
over `K.rect` of `dF p * (ψ p.1 * t p.2) + F p * (deriv ψ p.1 * t p.2)` is `ψ K.r₂ *
radialFaceMoment K F dF 1 t - ψ K.r₁ * radialFaceMoment K F dF 0 t`. -/
def RadialTracePair (K : CellBox) (F dF : ℝ × ℝ → ℂ) : Prop :=
  IntegrableOn F K.rect ∧ IntegrableOn (fun p => (p.1 : ℂ) * dF p) K.rect ∧
    (K.r₁ ≠ 0 → IntegrableOn dF K.rect) ∧
    ∀ (ψ t : ℝ → ℝ), ContDiff ℝ 1 ψ → Continuous t → (K.r₁ ≠ 0 ∨ ψ 0 = 0) →
      ∫ p in K.rect, (dF p * ((ψ p.1 * t p.2 : ℝ) : ℂ) + F p * ((deriv ψ p.1 * t p.2 : ℝ) : ℂ)) =
        ((ψ K.r₂ : ℝ) : ℂ) * radialFaceMoment K F dF 1 t - ((ψ K.r₁ : ℝ) : ℂ) * radialFaceMoment K F dF 0 t

/-- The vector `u` holds the coefficients and the face moments of the functions `F n a b`, whose
derivatives are `T n a b c`. In seven clauses: the strain slots of `u` are the coefficients
`B.coef K` of `F`, the radial and height face rows applied to `u` give the face moments, and `F`
times the line weight is integrable on `K.rect`. Also `F` with `T n a b 0` is a `RadialTracePair`,
`F` with `T n a b 2` is a `HeightWeakPair`, and `p.1 * T n a b 1 p` is the combination
`angularComb (azimuth m n)` of the `F n a' b' p` almost everywhere. -/
structure IsModeData {D : Type} [Fintype D] [DecidableEq D] {modes : Finset ℤ} {Q q : ℕ} (m : ℕ)
    (K : CellBox) (B : CellBases) (I : LowIndex D modes Q q) (F : modes → Fin 3 → Fin 3 → ℝ × ℝ → ℂ)
    (T : modes → Fin 3 → Fin 3 → Fin 3 → ℝ × ℝ → ℂ) (u : D → ℂ) : Prop where
  strain : ∀ n a b j l, u (I.strainSlot n a b j l) = B.coef K (F n a b) j l
  radial_face : ∀ n e a b l, (e = 0 → K.r₁ ≠ 0) →
    CellCert.CellFormula.linForm (I.radialFaceRow n e a b l) u = radialFaceMoment K (F n a b) (T n a b 0) e (B.heightPoly l)
  height_face : ∀ n e a b j,
    CellCert.CellFormula.linForm (I.heightFaceRow n e a b j) u = heightFaceMoment K (F n a b) (T n a b 2) e (B.radialPoly j)
  radial_trace : ∀ n a b, RadialTracePair K (F n a b) (T n a b 0)
  height_weak : ∀ n a b, HeightWeakPair K (F n a b) (T n a b 2)
  line_integrable : ∀ n a b, IntegrableOn (fun p => (K.lineWeight p.1 : ℂ) * F n a b p) K.rect
  angular_frame : ∀ n a b, ∀ᵐ p ∂(volume.restrict K.rect),
    (p.1 : ℂ) * T n a b 1 p = ∑ a' : Fin 3, ∑ b' : Fin 3, angularComb (azimuth m n) a b a' b' * F n a' b' p

/-- The combination `∑ a b, C a b * F a b p` of the nine entries with complex coefficients `C`. -/
def modeSum (C : Fin 3 → Fin 3 → ℂ) (F : Fin 3 → Fin 3 → ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  ∑ a : Fin 3, ∑ b : Fin 3, C a b * F a b p

open Classical in
def LocalComponentRadialStatement : Prop :=
  ∀ {D : Type} [Fintype D] [DecidableEq D] {modes : Finset ℤ} {Q q : ℕ} (m : ℕ) (K : CellBox) (B : CellBases)
    (I : LowIndex D modes Q q) (F : modes → Fin 3 → Fin 3 → ℝ × ℝ → ℂ)
    (T : modes → Fin 3 → Fin 3 → Fin 3 → ℝ × ℝ → ℂ) (u : D → ℂ),
    IsCellBox K → IsCellBases K B → 1 ≤ q → q + 1 ≤ Q → IsModeData m K B I F T u →
    ∀ (n : modes) (C : Fin 3 → Fin 3 → ℂ),
      quadFormValue (radialProjForm K B I n C + (if K.r₁ = 0 then 0 else radialInnerForm K B I n C)
          + radialOuterForm K B I n C) u =
        K.radialEnergy Q q (modeSum C (F n)) (modeSum C (fun a b => T n a b 0))

open Classical in
def LocalComponentHeightStatement : Prop :=
  ∀ {D : Type} [Fintype D] [DecidableEq D] {modes : Finset ℤ} {Q q : ℕ} (m : ℕ) (K : CellBox) (B : CellBases)
    (I : LowIndex D modes Q q) (F : modes → Fin 3 → Fin 3 → ℝ × ℝ → ℂ)
    (T : modes → Fin 3 → Fin 3 → Fin 3 → ℝ × ℝ → ℂ) (u : D → ℂ),
    IsCellBox K → IsCellBases K B → 1 ≤ q → q + 1 ≤ Q → IsModeData m K B I F T u →
    ∀ (n : modes) (C : Fin 3 → Fin 3 → ℂ),
      quadFormValue (heightProjForm K B I n C + (if K.r₁ = 0 then 0 else heightInnerForm K B I n C)
          + heightOuterForm K B I n C) u =
        K.heightEnergy Q q (modeSum C (F n)) (modeSum C (fun a b => T n a b 2))

open Classical in
def LocalComponentAngularStatement : Prop :=
  ∀ {D : Type} [Fintype D] [DecidableEq D] {modes : Finset ℤ} {Q q : ℕ} (m : ℕ) (K : CellBox) (B : CellBases)
    (I : LowIndex D modes Q q) (F : modes → Fin 3 → Fin 3 → ℝ × ℝ → ℂ)
    (T : modes → Fin 3 → Fin 3 → Fin 3 → ℝ × ℝ → ℂ) (u : D → ℂ),
    IsCellBox K → IsCellBases K B → 1 ≤ q → q + 1 ≤ Q → IsModeData m K B I F T u →
    ∀ (n : modes) (C : Fin 3 → Fin 3 → ℂ),
      quadFormValue (if K.r₁ = 0 then angularAxisForm K B I n (angularArray (azimuth m n) C)
          else angularOffForm K B I n (angularArray (azimuth m n) C)) u =
        K.angularEnergy Q (modeSum C (fun a b p => (p.1 : ℂ) * T n a b 1 p))

/-- The proposition that the energy form of a cell, evaluated on mode data `u`, is the weighted sum
of the energies of the modes. For a valid box with valid bases, `1 ≤ q`, `q + 1 ≤ Q`,
`IsModeData m K B I F T u` and weights `ew`, `vw`,
`quadFormValue (energyForm K B I m ew vw (fun _ => 0)) u` is the sum over `n` of `ew n` times the
radial, height and angular energies of the entries `F n a b` plus `vw n` times the same energies of
the three curl combinations. `LocalComponentRadialStatement`, `LocalComponentHeightStatement` and
`LocalComponentAngularStatement` state the three parts for one combination `C`. -/
def LocalEnergyValueStatement : Prop :=
  ∀ {D : Type} [Fintype D] [DecidableEq D] {modes : Finset ℤ} {Q q : ℕ} (m : ℕ) (K : CellBox) (B : CellBases)
    (I : LowIndex D modes Q q) (F : modes → Fin 3 → Fin 3 → ℝ × ℝ → ℂ)
    (T : modes → Fin 3 → Fin 3 → Fin 3 → ℝ × ℝ → ℂ) (u : D → ℂ),
    IsCellBox K → IsCellBases K B → 1 ≤ q → q + 1 ≤ Q → IsModeData m K B I F T u →
    ∀ (ew vw : ℤ → ℝ),
      quadFormValue (energyForm K B I m ew vw (fun _ => 0)) u =
        ∑ n : modes,
          (ew n * ∑ a : Fin 3, ∑ b : Fin 3,
              (K.radialEnergy Q q (F n a b) (T n a b 0) + K.heightEnergy Q q (F n a b) (T n a b 2)
                + K.angularEnergy Q (fun p => (p.1 : ℂ) * T n a b 1 p))
            + vw n * ∑ i : Fin 3,
              (K.radialEnergy Q q (fun p => curlComp (fun a b => F n a b p) i)
                  (fun p => curlComp (fun a b => T n a b 0 p) i)
                + K.heightEnergy Q q (fun p => curlComp (fun a b => F n a b p) i)
                  (fun p => curlComp (fun a b => T n a b 2 p) i)
                + K.angularEnergy Q (fun p => curlComp (fun a b => (p.1 : ℂ) * T n a b 1 p) i)))

/-- The proposition that the data of two local fields of second order combine to mode data of the
complex combination of the fields. If `Represents K B I m v₁ G₁ H₁ u₁` and
`Represents K B I m v₂ G₂ H₂ u₂`, then `fun d => u₁ d + Complex.I * u₂ d` is `IsModeData` for
`gradMode m n G₁ a b + Complex.I * gradMode m n G₂ a b` and `modeThird m n H₁ a b c + Complex.I *
modeThird m n H₂ a b c`. Here `K` is a valid cell box with valid bases `B`. -/
def LocalModeDataPairStatement : Prop :=
  ∀ {D : Type} [Fintype D] [DecidableEq D] {modes : Finset ℤ} {Q q : ℕ} (m : ℕ) (K : CellBox) (B : CellBases)
    (I : LowIndex D modes Q q) (v₁ : Space → Space) (G₁ : Space → (Space →L[ℝ] Space))
    (H₁ : Space → (Space →L[ℝ] Space →L[ℝ] Space)) (v₂ : Space → Space) (G₂ : Space → (Space →L[ℝ] Space))
    (H₂ : Space → (Space →L[ℝ] Space →L[ℝ] Space)) (u₁ u₂ : D → ℂ),
    IsCellBox K → IsCellBases K B → IsLocalSecondOrderField v₁ G₁ H₁ → IsLocalSecondOrderField v₂ G₂ H₂ →
    Represents K B I m v₁ G₁ H₁ u₁ → Represents K B I m v₂ G₂ H₂ u₂ →
    IsModeData m K B I (fun n a b p => gradMode m n G₁ a b p + Complex.I * gradMode m n G₂ a b p)
      (fun n a b c p => modeThird m n H₁ a b c p + Complex.I * modeThird m n H₂ a b c p)
      (fun d => u₁ d + Complex.I * u₂ d)

/-- The proposition that the radial, height and angular energies of a cell box do not change when
`F` and `dF` are changed on a null set. That is, if `F = F'` and `dF = dF'` almost everywhere on
`K.rect` for a valid cell box `K`, then `K.radialEnergy Q q F dF = K.radialEnergy Q q F' dF'`,
`K.heightEnergy Q q F dF = K.heightEnergy Q q F' dF'` and
`K.angularEnergy Q F = K.angularEnergy Q F'`. -/
def EnergyAeCongrStatement : Prop :=
  ∀ (K : CellBox), IsCellBox K → ∀ (Q q : ℕ) (F F' dF dF' : ℝ × ℝ → ℂ),
    F =ᵐ[volume.restrict K.rect] F' → dF =ᵐ[volume.restrict K.rect] dF' →
      K.radialEnergy Q q F dF = K.radialEnergy Q q F' dF' ∧ K.heightEnergy Q q F dF = K.heightEnergy Q q F' dF' ∧
        K.angularEnergy Q F = K.angularEnergy Q F'

end LocalField

end CertCell

end Breakdown
