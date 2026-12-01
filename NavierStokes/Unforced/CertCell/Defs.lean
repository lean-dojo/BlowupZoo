/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Cert.ExtendedCoerciveStatement
public import NavierStokes.Unforced.FracCell.CellDataDefs
public import NavierStokes.Unforced.CertCell.StatementDefs

/-!
# Definitions for the proofs of the cell layer: the negative form and the mode coefficients

The statements of the cell layer need a few objects beyond the conditions of a cell system, and we
define them here. The main one is `Breakdown.CertCell.CellLayerData.formNeg`, with values in
`[0, ∞]`: the sum over the labels of the integrals over the half plane of the negative part of
`labelDensity · r`, plus the integral of `stretchNegMean · r`.
`Breakdown.CertCell.ModeCoefficients.modeDensity_eq_value` writes the density of a mode as a
quadratic form in five norms. `NavierStokes.Unforced.CertCell.TopStatements` and
`NavierStokes.Unforced.CertCell.FormNegativeFinite` use them.

## Motivation

The definitions that the condition of a cell system unfolds to are kept in one large file.
The statements of the proof need a few more objects: the negative part of the half plane
form, the mean of the stretch form, the right side of the pairing with the multiplier field,
and the value of the five coefficients of a mode. This module defines them. It serves the
cell layer, which derives the coercive estimate of an extended certificate from a cell
system (question `unforced`).

## The idea

At a point `(r, z)` of the half plane the density of a mode is a diagonal quadratic form in
five numbers: the norms of the mode of the second derivative (`x2`), of its curl part (`xc`),
of the mode of the gradient (`x1`), of its curl (`xo`) and of the mode of the velocity (`x0`):
`value = hess·x2² + curlHess·xc² + curl·xo² + strain·x1² + velocity·x0²`. The five coefficients
come from the piece weights. `formNeg` is the sum over the labels of the integrals over the
half plane of the negative part of `density · r`, plus the integral of the negative part of
the stretch form, averaged over one period and all rotations. With `formPos` it splits the
integral of the density into two terms in `[0, ∞]`. `multiplierRight w v G H ψ` is the number
that the definition of a multiplier field prescribes for its pairing with a test field `ψ`:
`∫∫ (−tr H)·ψ` plus the sum over the modes of the terms weighted by the eps pieces (on curls)
and by the mu pieces (on velocities).

## Main results

* **definition** `Breakdown.CertCell.CellLayerData.formNeg`: the negative half plane form of a
  perturbation at the parameter `q`, with values in `[0, ∞]`.
* **definition** `Breakdown.CertCell.CellLayerData.stretchNegMean`,
  `Breakdown.CertCell.CellLayerData.meanStretch`: the average over `τ ∈ [0, 1]` and
  `φ ∈ [0, 2π]`, with the factor `1/(2π)`, of the negative part of the stretch form, respectively
  of the stretch form, at the point `(r, z)` rotated by `φ`.
* **definition** `Breakdown.CertCell.multiplierRight`: the right side of the pairing of a
  multiplier field of `(v, G, H)` with a field `ψ`, for piece weights `w`.
* **definition** `Breakdown.CertCell.ModeCoefficients.value`: the quadratic form of the five
  coefficients displayed above.
* **all** `Breakdown.CertCell.ModeCoefficients.modeDensity_eq_value`: for all piece weights,
  the density of the mode `labelHarmonic m ι` at `planePoint p` is the value of the
  coefficients `ofPieces w P h wt m ι p`.
* **definition** `Breakdown.CertCell.labelHess`, `Breakdown.CertCell.labelTimeFreq`: the mode of
  the second derivative with the label `ι` at the point `(r, z)`, and the frequency
  `2π · labelTime ι / P`.
* **definition** `Breakdown.CertCell.CellLayerData.modelHess`: the family `q ↦ D.givenHess`, the
  second derivative of the model, which does not depend on the parameter.

The module has 9 further definitions; they are not listed.

* **general lemma** `Breakdown.CertCell.formNeg_withCoercivity`, in the last section of the file:
  basic facts that several modules use. Each has its own docstring.

## Relations

The module builds on `NavierStokes.Unforced.CertCell.StatementDefs` (`CellLayerData`,
`labelHarmonic`, `planePoint`, `formPos`, `Breakdown.CertCell.ModeCoefficients.ofPieces`) and on
the stretch form of `NavierStokes.Unforced.Cert.ExtendedCoerciveDefs`.
`NavierStokes.Unforced.CertCell.TopStatements` uses `formNeg` and `multiplierRight` in the half
plane form bound, `NavierStokes.Unforced.CertCell.ActuatorPairing` proves the pairing identity
for `multiplierRight`, and `NavierStokes.Unforced.CertCell.FormNegativeFinite` uses
`modeDensity_eq_value`.

## What stays open

Nothing: the module has definitions and one identity that holds by unfolding.
-/

@[expose] public section

open scoped ENNReal
open MeasureTheory

noncomputable section

namespace Breakdown

namespace CertCell

open CellCert.CellAnalysis (CellBox IsCellBox cylPoint radialUnit angularUnit axialUnit)

def labelTimeFreq (P : ℝ) (ι : ℤ × ℤ) : ℝ := 2 * Real.pi * (labelTime ι : ℝ) / P

def labelHess (m : ℕ) (ι : ℤ × ℤ) (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (p : ℝ × ℝ) :
    Fin 3 × Fin 3 × Fin 3 → ℂ :=
  modeSecondDeriv (labelHarmonic m ι) H 0 (planePoint p)

namespace CellLayerData

variable {k : ℕ} {C : Type} {nE nM : ℕ} (D : CellLayerData k C nE nM)

/-- The family `q ↦ D.givenHess`, the second derivative of the model, which does not depend on the
parameter. -/
def modelHess : (Fin k → ℝ) → ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space) := fun _ => D.givenHess

end CellLayerData

/-- The number that the definition of a multiplier field of `(v, G, H)` prescribes for its pairing
with a field `ψ`, for piece weights `w`. It is `∫∫ (−tr H)·ψ` over a period plus the sum over the
modes of the terms weighted by the eps pieces, on the curls of the modes of `G` and of `∇ψ`, and by
the mu pieces, on the modes of `v` and `ψ`. -/
def multiplierRight {C : Type} {nE nM : ℕ} (w : PieceWeights C nE nM) (v : ℝ → Space → Space)
    (G : ℝ → Space → (Space →L[ℝ] Space)) (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space))
    (ψ : ℝ → Space → Space) : ℝ :=
  (∫ σ in Set.Icc (0 : ℝ) 1, ∫ y, inner ℝ (-secondDerivTrace (H σ y)) (ψ σ y))
    + ∑' ι : ℤ × ℤ, ∫ σ in Set.Icc (0 : ℝ) 1, ∫ y,
      ((∑ β : Fin nE, (Complex.I * ((PieceWeights.sgn (w.epsP β).modes ι * (w.epsP β).wt y : ℝ) : ℂ)
          * cdot (curlOfGrad (modeGrad ι G σ y)) (curlOfGrad (modeGrad ι (gradField ψ) σ y))).re)
        + ∑ β : Fin nM, (Complex.I * ((PieceWeights.sgn (w.muP β).modes ι * (w.muP β).wt y : ℝ) : ℂ)
          * cdot (modeVel ι v σ y) (modeVel ι ψ σ y)).re)

namespace CellLayerData

variable {k : ℕ} {C : Type} {nE nM : ℕ} (D : CellLayerData k C nE nM)

def meanStretch (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space)) (p : ℝ × ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * ∫ τ in (0 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi),
    CoerciveWeak.stretchFormWith D.given D.givenHess v G τ (axialRot φ (planePoint p))

def stretchNegMean (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space)) (p : ℝ × ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (1 / (2 * Real.pi)) * ∫⁻ τ in Set.Icc (0 : ℝ) 1, ∫⁻ φ in Set.Icc (0 : ℝ) (2 * Real.pi),
    ENNReal.ofReal (-CoerciveWeak.stretchFormWith D.given D.givenHess v G τ (axialRot φ (planePoint p)))

/-- The negative half plane form of a perturbation at the parameter `q`, with values in `[0, ∞]`. It
is the sum over the labels of the integrals over the half plane of the negative part of
`labelDensity · r`, plus the integral of `stretchNegMean · r`. -/
def formNeg (q : Fin k → ℝ) (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
    (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) : ℝ≥0∞ :=
  (∑' ι : ℤ × ℤ, ∫⁻ p in halfPlane, ENNReal.ofReal (-(D.labelDensity q v G H ι p * p.1)))
    + ∫⁻ p in halfPlane, D.stretchNegMean v G p * ENNReal.ofReal p.1

end CellLayerData

namespace ModeCoefficients

/-- The diagonal quadratic form of the five coefficients of a mode:
`hess·x2² + curlHess·xc² + curl·xo²` plus `strain·x1² + velocity·x0²`. The five numbers stand for
the norms of the mode of the second derivative (`x2`), of its curl part (`xc`), of the mode of the
gradient (`x1`), of its curl (`xo`) and of the mode of the velocity (`x0`). -/
def value (a : ModeCoefficients) (x2 xc x1 xo x0 : ℝ) : ℝ :=
  a.hess * x2 ^ 2 + a.curlHess * xc ^ 2 + a.curl * xo ^ 2 + a.strain * x1 ^ 2 + a.velocity * x0 ^ 2

/-- For all piece weights, the density of the mode `labelHarmonic m ι` at `planePoint p` is the
value of the coefficients `ofPieces w P h wt m ι p`. -/
theorem modeDensity_eq_value {C : Type} {nE nM : ℕ} (w : PieceWeights C nE nM) (P : ℝ) (h : HarmonicBounds)
    (wt : Space → ℝ) (m : ℕ) (ι : ℤ × ℤ) (p : ℝ × ℝ) (x2 xc x1 xo x0 : ℝ) :
    w.modeDensity P h wt (labelHarmonic m ι) (planePoint p) x2 xc x1 xo x0
      = (ofPieces w P h wt m ι p).value x2 xc x1 xo x0 := by
  simp only [PieceWeights.modeDensity, value, ofPieces]

end ModeCoefficients

end CertCell

end Breakdown

/-! ### Lemmas shared by several modules -/

namespace Breakdown.CertCell

open MeasureTheory in
open scoped ENNReal in
/-- If `(D.pieces q).c = D.coercivity`, then replacing the constant `c` of all pieces by
`D.coercivity` does not change `formNeg` at `q`:
`(D.withFormCoercivity D.coercivity).formNeg q v G H = D.formNeg q v G H`. The pieces at `q`
are unchanged. -/
theorem formNeg_withCoercivity {k : ℕ} {C : Type} {nE nM : ℕ} (D : CellLayerData k C nE nM)
    (q : Fin k → ℝ) (hc : (D.pieces q).c = D.coercivity) (v : ℝ → Space → Space)
    (G : ℝ → Space → (Space →L[ℝ] Space)) (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) :
    (D.withFormCoercivity D.coercivity).formNeg q v G H = D.formNeg q v G H := by
  have hp : (D.withFormCoercivity D.coercivity).pieces q = D.pieces q := by
    simp only [CellLayerData.withFormCoercivity]
    rw [← hc]
  unfold CellLayerData.formNeg CellLayerData.labelDensity
  rw [hp]
  rfl

end Breakdown.CertCell
