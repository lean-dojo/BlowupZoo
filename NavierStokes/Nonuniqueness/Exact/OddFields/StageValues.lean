/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.OddFields.NodeFormulas
public import NavierStokes.Nonuniqueness.Exact.OddFields.StagePrograms
public import PDE.Analysis.SpecialFunctions.Trigonometric.QuarterSinModes

/-!
# The numbers that the mass rows of a stored odd field approximate

## Motivation

The kernel programs of `Exact/OddFields/StagePrograms.lean` compute integer rows for a field in
the stored odd layout `Eigenpair.CandidateCoefficients`. Which real numbers do these integers
stand for, and in which form do the six weighted tables of the field at a node of the mass rule
have to be written so that the rows approximate them?

## The idea

A table of a frame component is a sum over the spherical columns `l` of a column sum in `β`
times an angular part in `θ`. The column sum of the radial component is the radial array
against the radial modes of the column, that of the polar component the polar overwrite
against the same modes, that of the swirl the swirl array against the even sines
(`columnValue`); at `β = π/2` the mass rule takes their `β`-derivatives (`columnDeriv`). The
angular parts are the zonal harmonic of degree `2l+1`, minus its derivative, and
`sin((2l+2)θ)` (`columnAngular`). The six tables of `Candidates/OddGramSplit.lean` are the two
parts of each component: the column `0` of the radial and the polar component, and the columns
`l ≥ 1` with all the swirl (`partMask`).

The first stage of the program multiplies a column sum by `2^(D+62)` and by a scale `λ` that
keeps its numbers in the slots: `2⁻¹⁰` for the radial component and the swirl, and
`-(2l+1)(2l+2) / 2⁹` for the polar component (`stageScale`). The polar column sum is
`-1/((2l+1)(2l+2))` times a sum against the divergence of the radial modes, and the first stage
takes four times the divergence over `2¹¹`. The term `k` of the
first stage stands for the number `stageMode`: a radial mode over `2¹⁰`, its derivative at
`π/2` over `2¹⁰`, or four times its divergence over `2¹¹`. The node value that the rounded
slots stand for is their sum against the angular parts divided by the scale (`partPhi`,
`roundedPartV`).

## Main results

Definitions only.

* `Eigenpair.columnAngular`, `partMask`, `angularGram`, `stageScale`, `partPhi` (scope: all `L`):
  the angular parts, the two parts of a component, the Gram numbers of the angular parts for
  the weight `sin θ` on `[0, π/2]`, the scales, the scaled angular parts.
* `Eigenpair.fourDivergence`, `stageMode`, `stageWeight` (all `N`, `M`): the numbers of the
  terms of the first stage and one bound for them.
* `CandidateCoefficients.columnValue`, `columnDeriv` (all stored odd fields): the column sums
  and their `β`-derivatives at `π/2`.
* `CandidateCoefficients.massColumn`, `massNodeValue` (all stored odd fields with 300 by 150
  modes): the column sums and the six tables at the nodes of the mass rule with 303 and 612
  intervals.
* `OddFields.FieldRows` (all stored odd fields with 150 columns, all `M`, all grids `2^-D`,
  slot widths `w`, bounds `d`): the radial and swirl rows hold the numerators of the arrays.
* `OddFields.roundedPartV` (all rows, all grids): the node values from rounded rows.

## Relations

`columnValue` is made of `radialEvaluation` (`Profile/Eigenpair/RadialReconstruction.lean`)
and `CandidateCoefficients.overwrittenPolar` (`Profile/Eigenpair/Candidate.lean`);
`columnAngular` of `scalarAngularBasis`, `polarAngularBasis`
(`Profile/Eigenpair/AngularConversion.lean`) and `evenSineMode`. `massNodeValue` is
`nodeComponent` (`Exact/OddFields/NodeFormulas.lean`) with the sign of level 8's `massNodeT` at
the last node; the even twin is `DecayingCoefficients.massNodeValue`
(`Exact/Trial/MassRows.lean`), and `roundedPartV` is the twin of `roundedNodeV` there.
`FieldRows` is the twin of level 8's `FiniteRank.FieldRows`
(`Profile/FiniteRank/InteractionFactors.lean`) without polar rows. The statements about these
definitions are in `ColumnSums.lean`, `AngularGram.lean`, `AngularMatrix.lean`,
`StageCoefs.lean`, `StageSound.lean` and `MassRows.lean` of this folder.

## What stays open

Nothing here: a definition proves nothing.
-/

@[expose] public noncomputable section

namespace NavierStokes.SpectralProfile.Eigenpair

/-! ### The angular parts -/

/-- The angular part of the column `l` of component `c` of a stored odd field: the scalar
angular basis (`c = 0`, the zonal harmonic of degree `2l+1`), the polar angular basis (`c = 1`,
minus its derivative), `sin((2l+2)θ)` for the swirl (`c = 2`). -/
def columnAngular (L : ℕ) (c : Fin 3) (l : Fin L) (θ : ℝ) : ℝ :=
  ![scalarAngularBasis L l θ, polarAngularBasis L l θ, evenSineMode l θ] c

/-- `1` if the column `l` of component `c` belongs to the part `i` of the component, else `0`.
Part `0` is the column `0` of the radial and of the polar component, part `1` is the columns
`l ≥ 1` of these and all columns of the swirl. -/
def partMask (i : Fin 2) (c : Fin 3) (l : ℕ) : ℝ :=
  if c = 2 then (if i = 0 then 0 else 1)
  else if i = 0 then (if l = 0 then 1 else 0) else (if l = 0 then 0 else 1)

/-- The Gram numbers of the angular parts of component `c` under the sine rule on `[0, π/2]`:
`1/(4l+3)` and `(2l+1)(2l+2)/(4l+3)` on the diagonal for the radial and the polar component,
which are the integrals for the weight `sin θ`, and the moments
`(μ_|l-l'| - μ_(l+l'+2)) / 2`, `μ_k = 1/(1-4k²)`, of the rule for the swirl. -/
def angularGram (c : Fin 3) (l l' : ℕ) : ℝ :=
  ![if l = l' then 1 / (4 * (l : ℝ) + 3) else 0,
    if l = l' then (2 * (l : ℝ) + 1) * (2 * l + 2) / (4 * l + 3) else 0,
    (PDE.Analysis.quarterSinMoment (max l l' - min l l') -
      PDE.Analysis.quarterSinMoment (l + l' + 2)) / 2] c

/-- The scale `λ` of the first stage of component `c` in the column `l`: a slot of the first
stage is `2^(D+62) λ` times the column sum. -/
def stageScale (c : Fin 3) (l : ℕ) : ℝ :=
  ![1 / 2 ^ 10, -((2 * (l : ℝ) + 1) * (2 * l + 2)) / 2 ^ 9, 1 / 2 ^ 10] c

/-- The angular part of the table `p = (part, component)` in the column `l`, divided by the
scale of the first stage: what a rounded slot of the first stage is multiplied with. -/
def partPhi (L : ℕ) (p : Fin 2 × Fin 3) (l : Fin L) (θ : ℝ) : ℝ :=
  partMask p.1 p.2 l * columnAngular L p.2 l θ / stageScale p.2 l

/-! ### The numbers of the first stage -/

/-- Four times the compactified divergence of a radial mode at `β`:
`6 cos((2m+1)β) + (2m+2) cos((2m+3)β) - 2m cos((2m-1)β)` for the first column and
`6 sin((2m+2)β) + (2m+3) sin((2m+4)β) - (2m+1) sin(2mβ)` for the later ones. -/
def fourDivergence (first : Bool) (m : ℕ) (β : ℝ) : ℝ :=
  if first then
    6 * Real.cos ((2 * (m : ℝ) + 1) * β) + (2 * (m : ℝ) + 2) * Real.cos ((2 * (m : ℝ) + 3) * β) -
      2 * (m : ℝ) * Real.cos ((2 * (m : ℝ) - 1) * β)
  else
    6 * Real.sin ((2 * (m : ℝ) + 2) * β) + (2 * (m : ℝ) + 3) * Real.sin ((2 * (m : ℝ) + 4) * β) -
      (2 * (m : ℝ) + 1) * Real.sin (2 * (m : ℝ) * β)

/-- The number that the term `k` of the first stage of component `c` stands for at the node
`a π/(2N)`, or at `β = π/2` for `last`. With `m = k` for the later columns (`k < M`, and every
`k` of the swirl) and `m = k - M` for the first column: the radial mode over `2¹⁰`, at
`β = π/2` its derivative `(-1)^(m+1) (2m+2)` or `(-1)^(m+1) (2m+1)` over `2¹⁰`, and for the
polar component four times the divergence of the mode over `2¹¹`, zero at `β = π/2`. -/
def stageMode (N M a : ℕ) (last : Bool) (c k : ℕ) : ℝ :=
  if c = 1 then
    if last then 0
    else if k < M then fourDivergence false k (a * Real.pi / (2 * N)) / 2 ^ 11
    else fourDivergence true (k - M) (a * Real.pi / (2 * N)) / 2 ^ 11
  else if c = 2 ∨ k < M then
    if last then (-1) ^ (k + 1) * (2 * (k : ℝ) + 2) / 2 ^ 10
    else Real.sin ((2 * (k : ℝ) + 2) * (a * Real.pi / (2 * N))) / 2 ^ 10
  else
    if last then (-1) ^ (k - M + 1) * (2 * ((k - M : ℕ) : ℝ) + 1) / 2 ^ 10
    else Real.cos ((2 * ((k - M : ℕ) : ℝ) + 1) * (a * Real.pi / (2 * N))) / 2 ^ 10

/-- One bound for the numbers `stageMode` of a field with `M` radial modes, and for `2^62`
times the distance of the numbers of the program from them. -/
def stageWeight (M : ℕ) : ℝ := (4 * (M : ℝ) + 10) / 2 ^ 11 + 2

namespace CandidateCoefficients

open PDE.Analysis PDE.Analysis.TrigPoly2 Finset

variable {M L : ℕ} (B : CandidateCoefficients M L)

/-! ### The column sums -/

/-- The column sum of component `c` in the column `l` at `β`: the radial array against the
radial modes of the column, the polar overwrite against the same modes, the swirl array
against the even sines. -/
def columnValue (c : Fin 3) (l : Fin L) (β : ℝ) : ℝ :=
  ![radialEvaluation M l β (fun m ↦ B.radial m l),
    radialEvaluation (M + 1) l β (fun m ↦ B.overwrittenPolar m l),
    ∑ m : Fin M, B.swirl m l * evenSineMode m β] c

/-- The `β`-derivative of the column sum of component `c` in the column `l` at `β = π/2`. The
polar one is zero. -/
def columnDeriv (c : Fin 3) (l : Fin L) : ℝ :=
  ![∑ m : Fin M, B.radial m l * radialModeDerivative l m (Real.pi / 2), 0,
    ∑ m : Fin M, B.swirl m l *
      ((2 * (m : ℝ) + 2) * Real.cos ((2 * (m : ℝ) + 2) * (Real.pi / 2)))] c

/-- The column sum at the row `a` of the mass rule with 303 intervals: its value at
`a π/606`, and its `β`-derivative at the last row `β = π/2`. -/
def massColumn (B : CandidateCoefficients 300 150) (c : Fin 3) (l : Fin 150) (a : Fin 304) : ℝ :=
  if (a : ℕ) = 303 then B.columnDeriv c l
  else B.columnValue c l ((a : ℕ) * Real.pi / (2 * 303))

/-- The table `p` of a stored odd field at the node `(a, b)` of the mass rule with 303 and 612
intervals, its `β`-derivative at the last row: `nodeComponent` with the sign of level 8's
`massNodeT`. Twin of `DecayingCoefficients.massNodeValue`. -/
def massNodeValue (B : CandidateCoefficients 300 150) (p : Fin 2 × Fin 3) (a : Fin 304)
    (b : Fin 613) : ℝ :=
  if (a : ℕ) = 303 then -B.nodeComponent 303 612 p a b else B.nodeComponent 303 612 p a b

end CandidateCoefficients

end NavierStokes.SpectralProfile.Eigenpair

namespace NavierStokes.Nonuniqueness.Exact.OddFields

open CAS.Numerics NavierStokes.SpectralProfile.Eigenpair
open NavierStokes.Nonuniqueness.FiniteRank (massRounded)

/-- **The radial and swirl rows of a stored odd field.** The rows `rad m`, `sw m` hold the
numerators of the radial and the swirl array on the grid `2^-D` in 150 signed slots of width
`w`, of absolute value at most `d`. The polar array is not stored: it is the overwrite of the
radial one. Twin of level 8's `FiniteRank.FieldRows`. -/
structure FieldRows {M : ℕ} (B : CandidateCoefficients M 150) (D w d : ℕ) (rad sw : ℕ → ℕ) :
    Prop where
  /-- Every radial coefficient is its numerator over `2^D`. -/
  rad_eq : ∀ (m : Fin M) (l : Fin 150), B.radial m l = (signedSlot w l (rad m) : ℝ) / 2 ^ D
  /-- Every swirl coefficient is its numerator over `2^D`. -/
  sw_eq : ∀ (m : Fin M) (l : Fin 150), B.swirl m l = (signedSlot w l (sw m) : ℝ) / 2 ^ D
  /-- A radial row has 150 slots of width `w`. -/
  rad_lt : ∀ m < M, rad m < 2 ^ (w * 150)
  /-- A swirl row has 150 slots of width `w`. -/
  sw_lt : ∀ m < M, sw m < 2 ^ (w * 150)
  /-- The radial numerators are at most `d` in absolute value. -/
  rad_le : ∀ m < M, ∀ l < 150, (signedSlot w l (rad m)).natAbs ≤ d
  /-- The swirl numerators are at most `d` in absolute value. -/
  sw_le : ∀ m < M, ∀ l < 150, (signedSlot w l (sw m)).natAbs ≤ d

/-- The node value of the table `p` of field `j` from the rounded slots of the row `X j c a` of
150 slots of 127 bits and the scaled angular parts, on the grid `2^-g`. Twin of
`roundedNodeV`. -/
def roundedPartV {n : ℕ} (g : ℕ) (X : ℕ → ℕ → ℕ → ℕ) (j : Fin n) (p : Fin 2 × Fin 3)
    (a : Fin 304) (b : Fin 613) : ℝ :=
  (∑ l : Fin 150, (massRounded (X j p.2 a) l : ℝ) *
    partPhi 150 p l ((b : ℕ) * Real.pi / (2 * 612))) / 2 ^ g

end NavierStokes.Nonuniqueness.Exact.OddFields
