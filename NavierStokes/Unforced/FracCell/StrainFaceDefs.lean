/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.FracCell.FormulaDataDefs
public import PDE.Analysis.Scalar.Definitions

/-!
# Face values of a field on a cell, and the statements that reduce them to the cell data

A moment on a face is written as an integral over the cell, so it is defined for modes with only
weak derivatives. We define four face values of a field tuple, among them
`Breakdown.CellCert.CellFormula.CellLayout.sideVelocityValue`, the moment of a velocity mode, and
state the rules that, for admissible tuples, reduce face moments of the gradient to them. One rule,
`Breakdown.CellCert.CellFormula.RadialTurnStatement`, says that on a radial face of radius `c ≠ 0`
the moment of `G_{a1}` against a polynomial is `1/c` times `turnValue`.
`NavierStokes.Unforced.FracCell.StrainFaceGuarded` composes the rules, which other modules prove.

## Motivation

Which facts about traces on the faces of a cell are needed to express every moment of the
gradient on a face by the cell data? This module defines the face values of an admissible
field and states those facts as propositions, one for each rule. The other modules of the
family prove them. It serves the analogue with fractional dissipation, in the bound for one
cell (question `unforced`). The cell layer of the unforced equations uses the same
definitions for its local fields.

## The idea

A cell is a rectangle `[r₁, r₂] × [z₁, z₂]`. Its four faces are numbered `e = 0, 1` (the
radial faces `r = r₁`, `r = r₂`) and `e = 2, 3` (the faces `z = z₁`, `z = z₂`). The moment of
a function on a face is written as an integral over the whole cell (`radialFaceMoment`,
`heightFaceMoment`), so that it is defined for modes that have only weak derivatives. With
these the module defines, for an angular mode `n` and a test function on the face: the moment
of a velocity component (`sideVelocityValue`), of its derivative across the face
(`sideGradientValue`), the value at a corner (`cornerValue`), and the combination of velocity
moments that the derivative in the angle produces (`turnValue`). The statements say that the
first two are given by rows of the data when the test function is a polynomial of bounded
degree, and that the moments of the other entries of the gradient reduce to these values.

## Main results

Apart from the basic lemmas of its last section, the module has definitions only.

* **definition** `Breakdown.CellCert.CellFormula.IsPolyFn`, `PDE.Analysis.IsPolyFun` (in
  `PDE.Analysis.Scalar.Definitions`): a real function is a polynomial of degree at most `D`;
  of any degree.
* **definition** `Breakdown.CellCert.CellFormula.CellLayout.sideVelocityValue`,
  `Breakdown.CellCert.CellFormula.CellLayout.sideGradientValue`,
  `Breakdown.CellCert.CellFormula.CellLayout.cornerValue`,
  `Breakdown.CellCert.CellFormula.CellLayout.turnValue`: the four face values described
  above. `turnValue` is `i k v₀ - v₁`, `i k v₁ + v₀`, `i k v₂` for the components
  `a = 0, 1, 2`, with `k = n m` and `v_a` the velocity moments.
* **definition** `Breakdown.CellCert.CellFormula.SideVelocityEvalStatement`,
  `Breakdown.CellCert.CellFormula.SideGradientEvalStatement`: for an admissible field in a
  valid cell layout, a resolved mode and a face (not the inner face of a cell on the axis),
  the row `sideVelocityRow` (`sideGradientRow`) applied to the data gives the velocity moment
  (the moment of the derivative across the face) against every polynomial of degree at most
  `degSide + 1` (`degSide`).
* **definition** `Breakdown.CellCert.CellFormula.RadialTangentStatement`: on a radial face
  (not the inner face of a cell on the axis) the moment of `∂_z v_a` against a polynomial `t`
  is `t(z₂)` times the upper corner value minus `t(z₁)` times the lower corner value minus
  the velocity moment against `t'`.
* **definition** `Breakdown.CellCert.CellFormula.RadialTurnStatement`: on such a radial face
  of radius `c` the moment of the angular entry `G_{a1}` is `1/c` times `turnValue`.
* **definition** `Breakdown.CellCert.CellFormula.HeightNormalStatement`: on a face
  `z = const` the moment of `∂_r v_a` with the weight `r` is `r₂ t(r₂)` times the outer
  corner value minus `r₁ t(r₁)` times the inner corner value minus the velocity moment
  against `(r t)'`.
* **definition** `Breakdown.CellCert.CellFormula.HeightTurnStatement`: on a face `z = const`
  the moment of `G_{a1}` with the weight `r` equals `turnValue`.
* **definition** `Breakdown.CellCert.CellFormula.SideStripIntegrableStatement`: the
  integrands of the velocity moments and of the moments of the derivative across the face are
  integrable on the cell, for each face (not the inner face of a cell on the axis).

One further definition gives the position of the face opposite to a face (`sideOther`); the position of
the face itself is `faceLevel` of `NavierStokes.Unforced.FracCell.StatementDefs`.

* **general lemma** `Breakdown.CellCert.CellFormula.polyFn_any`,
  `Breakdown.CellCert.CellFormula.polyFn_deriv`, `Breakdown.CellCert.CellFormula.polyFn_mono`,
  `Breakdown.CellCert.CellFormula.polyFn_mulX`, `Breakdown.CellCert.CellFormula.polyFn_sum`, in the
  last section of the file: basic facts that several modules use. Each has its own docstring.

## Relations

The module imports `NavierStokes.Unforced.FracCell.FormulaDataDefs`, which defines
`Breakdown.CellCert.CellFormula.radialFaceMoment`,
`Breakdown.CellCert.CellFormula.heightFaceMoment` and the goal of the family,
`Breakdown.CellCert.CellFormula.StrainFaceStatement`. The statements are proved in
`NavierStokes.Unforced.FracCell.StrainFaceSides`,
`NavierStokes.Unforced.FracCell.StrainFaceRadialTangent`,
`NavierStokes.Unforced.FracCell.StrainFaceRadialTurn`,
`NavierStokes.Unforced.FracCell.StrainFaceHeightNormal`,
`NavierStokes.Unforced.FracCell.StrainFaceHeightTurn` and
`NavierStokes.Unforced.FracCell.StrainFaceSideStripIntegrable`.
`NavierStokes.Unforced.FracCell.SegmentExpand` and
`NavierStokes.Unforced.CertCell.LocalFieldDefs2` also import the module.

## What stays open

Apart from the basic lemmas of the last section, nothing is proved here. All the listed statements
are proved in the family, some of them from further statements on the angular modes that other
modules of the folder prove. -/

open PDE.Analysis

@[expose] public section

open MeasureTheory Matrix

noncomputable section

namespace Breakdown

namespace CellCert

namespace CellFormula

open SteadyCert Assembly CellAnalysis

def IsPolyFn (D : ℕ) (f : ℝ → ℝ) : Prop := ∃ p : Polynomial ℝ, p.natDegree ≤ D ∧ ∀ u, f u = p.eval u

namespace CellLayout

variable (L : CellLayout)

def sideVelocityValue {k : ℕ} (n : ℤ) (x : FieldTuple k) (e : Fin 4) (a : Fin 3) (f : ℝ → ℝ) : ℂ :=
  if e.val < 2 then radialFaceMoment L.box (L.velMode n x a) (L.gradModeOf n x a 0) (sideRadialIndex e) f
  else if sideHeightIndex e = 1 then
    heightStripMoment L.box.z₂ L.box.z₁ L.box.r₁ L.box.r₂ (fun _ => 1) (L.velMode n x a) (L.gradModeOf n x a 2) f
  else heightStripMoment L.box.z₁ L.box.z₂ L.box.r₁ L.box.r₂ (fun _ => 1) (L.velMode n x a) (L.gradModeOf n x a 2) f

def sideGradientValue {k : ℕ} (n : ℤ) (x : FieldTuple k) (e : Fin 4) (a : Fin 3) (t : ℝ → ℝ) : ℂ :=
  if e.val < 2 then radialFaceMoment L.box (L.gradModeOf n x a 0) (L.secondModeOf n x a 0 0) (sideRadialIndex e) t
  else heightFaceMoment L.box (L.gradModeOf n x a 2) (L.secondModeOf n x a 2 2) (sideHeightIndex e) t

def cornerValue {k : ℕ} (n : ℤ) (x : FieldTuple k) (i j : Fin 2) (a : Fin 3) : ℂ :=
  cornerMoment (if i = 0 then L.box.r₁ else L.box.r₂) (if i = 0 then L.box.r₂ else L.box.r₁)
    (if j = 0 then L.box.z₁ else L.box.z₂) (if j = 0 then L.box.z₂ else L.box.z₁)
    (L.velMode n x a) (L.gradModeOf n x a 0) (L.gradModeOf n x a 2) (L.secondModeOf n x a 0 2)

def turnValue {k : ℕ} (n : ℤ) (x : FieldTuple k) (e : Fin 4) (a : Fin 3) (f : ℝ → ℝ) : ℂ :=
  if a = 0 then (azimuth L.order n : ℂ) * Complex.I * L.sideVelocityValue n x e 0 f - L.sideVelocityValue n x e 1 f
  else if a = 1 then (azimuth L.order n : ℂ) * Complex.I * L.sideVelocityValue n x e 1 f + L.sideVelocityValue n x e 0 f
  else (azimuth L.order n : ℂ) * Complex.I * L.sideVelocityValue n x e 2 f

end CellLayout

def SideVelocityEvalStatement : Prop :=
  ∀ {k N : ℕ} (c : FracCellData k N) (K : CellBox) (S : CellScalars) (B : CellBases) (L : CellLayout),
    IsCellLayout c K S B L → ∀ x : FieldTuple k, IsAdmissible c x →
      ∀ (n : L.modes) (e : Fin 4) (a : Fin 3) (f : ℝ → ℝ), (e.val = 0 → K.r₁ ≠ 0) → IsPolyFn (L.degSide + 1) f →
        ∑ d, L.sideVelocityRow n e a f d * L.trueData x d = L.sideVelocityValue n x e a f

def SideGradientEvalStatement : Prop :=
  ∀ {k N : ℕ} (c : FracCellData k N) (K : CellBox) (S : CellScalars) (B : CellBases) (L : CellLayout),
    IsCellLayout c K S B L → ∀ x : FieldTuple k, IsAdmissible c x →
      ∀ (n : L.modes) (e : Fin 4) (a : Fin 3) (t : ℝ → ℝ), (e.val = 0 → K.r₁ ≠ 0) → IsPolyFn L.degSide t →
        ∑ d, L.sideGradientRow n e a t d * L.trueData x d = L.sideGradientValue n x e a t

def RadialTangentStatement : Prop :=
  ∀ {k N : ℕ} (c : FracCellData k N) (K : CellBox) (S : CellScalars) (B : CellBases) (L : CellLayout),
    IsCellLayout c K S B L → ∀ x : FieldTuple k, IsAdmissible c x →
      ∀ (n : ℤ) (e : Fin 4) (a : Fin 3) (t : ℝ → ℝ), e.val < 2 → (e.val = 0 → K.r₁ ≠ 0) → IsPolyFun t →
        radialFaceMoment L.box (L.gradModeOf n x a 2) (L.secondModeOf n x a 2 0) (CellLayout.sideRadialIndex e) t =
          ((t L.box.z₂ : ℝ) : ℂ) * L.cornerValue n x (CellLayout.sideRadialIndex e) 1 a
            - ((t L.box.z₁ : ℝ) : ℂ) * L.cornerValue n x (CellLayout.sideRadialIndex e) 0 a
            - L.sideVelocityValue n x e a (deriv t)

def RadialTurnStatement : Prop :=
  ∀ {k N : ℕ} (c : FracCellData k N) (K : CellBox) (S : CellScalars) (B : CellBases) (L : CellLayout),
    IsCellLayout c K S B L → ∀ x : FieldTuple k, IsAdmissible c x →
      ∀ (n : ℤ) (e : Fin 4) (a : Fin 3) (t : ℝ → ℝ), e.val < 2 → (e.val = 0 → K.r₁ ≠ 0) → IsPolyFun t →
        radialFaceMoment L.box (L.gradModeOf n x a 1) (L.secondModeOf n x a 1 0) (CellLayout.sideRadialIndex e) t =
          ((1 / L.sideRadius e : ℝ) : ℂ) * L.turnValue n x e a t

def HeightNormalStatement : Prop :=
  ∀ {k N : ℕ} (c : FracCellData k N) (K : CellBox) (S : CellScalars) (B : CellBases) (L : CellLayout),
    IsCellLayout c K S B L → ∀ x : FieldTuple k, IsAdmissible c x →
      ∀ (n : ℤ) (e : Fin 4) (a : Fin 3) (t : ℝ → ℝ), 2 ≤ e.val → IsPolyFun t →
        heightFaceMoment L.box (L.gradModeOf n x a 0) (L.secondModeOf n x a 0 2) (CellLayout.sideHeightIndex e) t =
          ((L.box.r₂ * t L.box.r₂ : ℝ) : ℂ) * L.cornerValue n x 1 (CellLayout.sideHeightIndex e) a
            - ((L.box.r₁ * t L.box.r₁ : ℝ) : ℂ) * L.cornerValue n x 0 (CellLayout.sideHeightIndex e) a
            - L.sideVelocityValue n x e a (deriv (fun r => r * t r))

def HeightTurnStatement : Prop :=
  ∀ {k N : ℕ} (c : FracCellData k N) (K : CellBox) (S : CellScalars) (B : CellBases) (L : CellLayout),
    IsCellLayout c K S B L → ∀ x : FieldTuple k, IsAdmissible c x →
      ∀ (n : ℤ) (e : Fin 4) (a : Fin 3) (t : ℝ → ℝ), 2 ≤ e.val → IsPolyFun t →
        heightFaceMoment L.box (L.gradModeOf n x a 1) (L.secondModeOf n x a 1 2) (CellLayout.sideHeightIndex e) t =
          L.turnValue n x e a t

namespace CellLayout

variable (L : CellLayout)

def sideOther (e : Fin 4) : ℝ :=
  (if e.val < 2 then L.box.r₁ + L.box.r₂ else L.box.z₁ + L.box.z₂) - faceLevel L e

end CellLayout

def SideStripIntegrableStatement : Prop :=
  ∀ {k N : ℕ} (c : FracCellData k N) (K : CellBox) (S : CellScalars) (B : CellBases) (L : CellLayout),
    IsCellLayout c K S B L → ∀ x : FieldTuple k, IsAdmissible c x →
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

end CellFormula

end CellCert

end Breakdown

/-! ### Lemmas shared by several modules -/

namespace Breakdown.CellCert.CellFormula

section

open MeasureTheory Matrix Set

/-- For every `D` and every real sequence `w`, the function `u ↦ ∑ i ∈ range (D + 1), w i * u ^ i`
is a polynomial function of degree at most `D` (`IsPolyFn D`). The polynomial is
`∑ i ∈ range (D + 1), C (w i) * X ^ i`, and each term has degree at most `i ≤ D`. -/
theorem polyFn_sum (D : ℕ) (w : ℕ → ℝ) :
    IsPolyFn D (fun u => ∑ i ∈ Finset.range (D + 1), w i * u ^ i) := by
  refine ⟨∑ i ∈ Finset.range (D + 1), Polynomial.C (w i) * Polynomial.X ^ i, ?_, ?_⟩
  · apply Polynomial.natDegree_sum_le_of_forall_le
    intro i hi
    exact (Polynomial.natDegree_C_mul_X_pow_le (w i) i).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
  · intro u
    simp [Polynomial.eval_finsetSum]

/-- If `f : ℝ → ℝ` is a polynomial function of degree at most `D` (`IsPolyFn D f`), then `deriv f`
is a polynomial function of degree at most `D - 1`, with the subtraction of natural numbers.
The derivative of the polynomial of `f` represents `deriv f`. -/
theorem polyFn_deriv {D : ℕ} {f : ℝ → ℝ} (h : IsPolyFn D f) : IsPolyFn (D - 1) (deriv f) := by
  obtain ⟨P, hP, hf⟩ := h
  have hfe : f = fun u => P.eval u := funext hf
  subst hfe
  exact ⟨Polynomial.derivative P, (Polynomial.natDegree_derivative_le P).trans (Nat.sub_le_sub_right hP 1),
    fun u => Polynomial.deriv P⟩

/-- If `f : ℝ → ℝ` is a polynomial function of degree at most `D` (`IsPolyFn D f`) and `D ≤ D'`,
then `f` is a polynomial function of degree at most `D'`. -/
theorem polyFn_mono {D D' : ℕ} {f : ℝ → ℝ} (h : IsPolyFn D f) (hD : D ≤ D') : IsPolyFn D' f := by
  obtain ⟨P, hP, hf⟩ := h
  exact ⟨P, hP.trans hD, hf⟩

/-- If `f : ℝ → ℝ` is a polynomial function of degree at most `D` (`IsPolyFn D f`), then
`r ↦ r * f r` is a polynomial function of degree at most `D + 1`. The polynomial of `f` is
multiplied by `X`. -/
theorem polyFn_mulX {D : ℕ} {f : ℝ → ℝ} (h : IsPolyFn D f) : IsPolyFn (D + 1) (fun r => r * f r) := by
  obtain ⟨P, hP, hf⟩ := h
  refine ⟨Polynomial.X * P, ?_, fun u => by simp [hf u]⟩
  calc (Polynomial.X * P).natDegree ≤ Polynomial.X.natDegree + P.natDegree := Polynomial.natDegree_mul_le
    _ ≤ 1 + D := add_le_add Polynomial.natDegree_X_le hP
    _ = D + 1 := by ring

/-- A polynomial function of degree at most `D` (`IsPolyFn D f`) is a polynomial function with no
bound on the degree (`IsAnyPolyFn f`). -/
theorem polyFn_any {D : ℕ} {f : ℝ → ℝ} (h : IsPolyFn D f) : IsPolyFun f := by
  obtain ⟨P, _, hf⟩ := h
  exact ⟨P, hf⟩

end

end Breakdown.CellCert.CellFormula
