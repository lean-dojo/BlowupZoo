/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.FormulaDataDefs
public import NavierStokes.Unforced.FracCell.StatementDefs
public import NavierStokes.Unforced.FracCell.StatementDefsLemmas.Core

/-!
# The data vector of a field in a cell and what it means to represent the field

The bound of one cell replaces a field by a finite vector of complex numbers, which holds the basis
coefficients of its gradient and velocity modes and determines the moments on the sides through face
rows. `Breakdown.CellCert.CellEnergy.Represents` says that a vector `u` holds these numbers for a
field `(v, G, H)` in a cell `K` with bases `B` and index structure `I`. The file has definitions and
three basic lemmas, and does not show that such a vector exists.
`NavierStokes.Unforced.FracCell.StEnergyProof` builds the energy setting on `Represents`.

## Motivation

The bound of one cell replaces a field by a finite vector of complex numbers. Which numbers
are meant, and when does a vector hold the numbers of a given field? This module defines the
relation. It serves the analogue with fractional dissipation, in the bound of one cell; the
cell layer of the unforced equations also reaches it (question `unforced`).

## The idea

The index set `D` of the vector is abstract; an index structure names the slots that matter.
For each resolved mode there are slots for the coefficients of the nine gradient modes and of
the three velocity modes in the orthonormal polynomial basis of the cell. There are also
linear functionals on the vector, the face rows, one for each side of the rectangle, each
pair of components and each test polynomial. A vector `u` represents a field if its
coefficient slots hold the coefficients of the modes and its face rows give the face moments:
the traces of the gradient modes on the sides, written as integrals over the rectangle with
the mode of the normal derivative. The face row of the side `r = r₁` is constrained only for a
cell that does not touch the axis.

## Main results

Apart from the basic lemmas of its last section, the module has only definitions.

* **definition** `Breakdown.CellCert.CellEnergy.dataVector`: the vector `(u, κ, ζ)` on the
  index set `D ⊕ (Fin k ⊕ Fin k)`, with the real vectors `κ`, `ζ` read as complex.
* **definition** `Breakdown.CellCert.CellEnergy.Represents`: `u` represents the field
  `(v, G, H)` in the cell `K` with bases `B` and index structure `I`: its strain slots are the
  basis coefficients of the gradient modes, its velocity slots those of the velocity modes,
  its radial face rows give the radial face moments against the height polynomials, and its
  height face rows give the height face moments against the radial polynomials.
* **general lemma** `Breakdown.CellCert.CellEnergy.lowPair_apply`,
  `Breakdown.CellCert.CellEnergy.lowRow_apply`, `Breakdown.CellCert.CellEnergy.quad_formOfRows`, in
  the last section of the file: basic facts that several modules use. Each has its own docstring.

## Relations

The face moments `Breakdown.CellCert.CellFormula.radialFaceMoment` and
`Breakdown.CellCert.CellFormula.heightFaceMoment` are defined in
`NavierStokes.Unforced.FracCell.FormulaDataDefs`, the index structure and the modes in
`NavierStokes.Unforced.FracCell.StatementDefs`. `NavierStokes.Unforced.FracCell.StEnergyProof`
builds the energy setting on `Represents`. Nineteen modules use `rowApply`, among them
`NavierStokes.Unforced.CertCell.LocalComponentAngular` and
`NavierStokes.Unforced.CertCell.LocalComponentRadial`.

The module uses the shared lemmas `Breakdown.CellCert.CellFormula.linForm` of
`NavierStokes.Unforced.FracCell.StatementDefs`.

## What stays open

Apart from the basic lemmas of the last section, nothing is proved here: the rest is definitions. It
does not show that a vector representing a given field exists. -/

@[expose] public section

open MeasureTheory Matrix

noncomputable section

namespace Breakdown

namespace CellCert

namespace CellEnergy

open CellAnalysis CellFormula

section Cell

variable {D : Type} [Fintype D] [DecidableEq D] {modes : Finset ℤ} {Q q : ℕ}
  (K : CellBox) (B : CellBases) (I : LowIndex D modes Q q)

end Cell

section Low

variable {D : Type} [Fintype D] [DecidableEq D] {modes : Finset ℤ} {Q q : ℕ} (I : LowIndex D modes Q q)

end Low

section Forms

open SteadyCert Assembly

variable {D : Type} [Fintype D] [DecidableEq D] {k N : ℕ} (c : FracCellData k N) (K : CellBox) (B : CellBases)
  (S : CellScalars) (Cl : CellClasses) {modes : Finset ℤ} {Q q : ℕ} (I : LowIndex D modes Q q)

def dataVector (u : D → ℂ) (κ ζ : Fin k → ℝ) : D ⊕ (Fin k ⊕ Fin k) → ℂ :=
  Sum.elim u (Sum.elim (fun i => ((κ i : ℝ) : ℂ)) (fun i => ((ζ i : ℝ) : ℂ)))

end Forms

/-- The vector `u` represents the field `(v, G, H)` in the cell `K` with bases `B` and index
structure `I`. Its strain slots hold the basis coefficients of the gradient modes and its velocity
slots those of the velocity modes. Its radial face rows give the radial face moments against the
height polynomials, for the side `r = K.r₁` only when `K.r₁ ≠ 0`, and its height face rows give the
height face moments against the radial polynomials. -/
structure Represents {D : Type} [Fintype D] [DecidableEq D] {modes : Finset ℤ} {Q q : ℕ}
    (K : CellBox) (B : CellBases) (I : LowIndex D modes Q q) (m : ℕ) (v : Space → Space)
    (G : Space → (Space →L[ℝ] Space)) (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)) (u : D → ℂ) : Prop where
  strain : ∀ n a b j l, u (I.strainSlot n a b j l) = B.coef K (gradMode m n G a b) j l
  velocity : ∀ n a j l, u (I.velocitySlot n a j l) = B.coef K (fun p => modeVec m n v p.1 p.2 a) j l
  radial_face : ∀ n e a b l, (e = 0 → K.r₁ ≠ 0) → CellFormula.linForm (I.radialFaceRow n e a b l) u =
    radialFaceMoment K (gradMode m n G a b) (radialGradMode m n H a b) e (B.heightPoly l)
  height_face : ∀ n e a b j, CellFormula.linForm (I.heightFaceRow n e a b j) u =
    heightFaceMoment K (gradMode m n G a b) (heightGradMode m n H a b) e (B.radialPoly j)

end CellEnergy

end CellCert

end Breakdown

/-! ### Lemmas shared by several modules -/

namespace Breakdown.CellCert.CellEnergy

section

open MeasureTheory Matrix
open scoped ComplexOrder

/-- The quadratic form of `formOfRows rows M` at `u` is the quadratic form of `M` at the vector of
row values: `CellFormula.quadFormValue (formOfRows rows M) u = (star x ⬝ᵥ (M *ᵥ x)).re`, where
`x i = rowApply (rows i) u`. The matrix `formOfRows rows M` is `Rᴴ * M * R` with
`R = Matrix.of rows`. -/
theorem quad_formOfRows {D ι : Type} [Fintype D] [DecidableEq D] [Fintype ι] (rows : ι → D → ℂ)
    (M : Matrix ι ι ℂ) (u : D → ℂ) :
    CellFormula.quadFormValue (formOfRows rows M) u =
      (star (fun i => CellFormula.linForm (rows i) u) ⬝ᵥ (M *ᵥ fun i => CellFormula.linForm (rows i) u)).re := by
  have hx : (fun i => CellFormula.linForm (rows i) u) = Matrix.of rows *ᵥ u := by
    ext i; simp [CellFormula.linForm, mulVec, dotProduct]
  unfold CellFormula.quadFormValue
  rw [formOfRows_eq, hx, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, star_mulVec]

/-- Applying the row `lowPairRow K B I n C' φ` to `u` gives the sum over `jl` in
`Fin (Q + 1) × Fin (Q + 1)` of `rectIntegral K (fun p => basisFn B jl.1 jl.2 p * φ p)` times
`rowApply (lowRow I n C' jl.1 jl.2) u`. The finite sums are exchanged. -/
theorem lowPair_apply {D : Type} [Fintype D] [DecidableEq D] {modes : Finset ℤ} {Q q : ℕ}
    (K : CellAnalysis.CellBox) (B : CellAnalysis.CellBases) (I : LowIndex D modes Q q) (n : modes) (C' : Fin 3 → Fin 3 → ℂ)
    (φ : ℝ × ℝ → ℝ) (u : D → ℂ) :
    CellFormula.linForm (lowPairRow K B I n C' φ) u = ∑ jl : Fin (Q + 1) × Fin (Q + 1),
      ((rectIntegral K (fun p => basisFn B jl.1 jl.2 p * φ p) : ℝ) : ℂ) * CellFormula.linForm (lowRow I n C' jl.1 jl.2) u := by
  simp only [CellFormula.linForm, lowPairRow, Finset.sum_mul, Fintype.sum_prod_type, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  refine Finset.sum_congr rfl (fun d _ => ?_)
  ring

/-- For every `u : D → ℂ`, applying the row `lowRow I n C' j l` to `u` gives
`rowApply (lowRow I n C' j l) u = ∑ a, ∑ b, C' a b * u (I.strainSlot n a b j l)`. The sum over
the index set `D` picks out the slot `I.strainSlot n a b j l`. -/
theorem lowRow_apply {D : Type} [Fintype D] [DecidableEq D] {modes : Finset ℤ} {Q q : ℕ}
    (I : LowIndex D modes Q q) (n : modes) (C' : Fin 3 → Fin 3 → ℂ) (j l : Fin (Q + 1)) (u : D → ℂ) :
    CellFormula.linForm (lowRow I n C' j l) u = ∑ a, ∑ b, C' a b * u (I.strainSlot n a b j l) := by
  simp only [CellFormula.linForm, lowRow, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  simp

end

end Breakdown.CellCert.CellEnergy
