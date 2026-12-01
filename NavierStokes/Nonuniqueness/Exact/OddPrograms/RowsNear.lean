/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Odd.ResidualTable
public import Upstream.PDEAtlas.Analysis.SpecialFunctions.Trigonometric.TrigPoly2Rows
public import Upstream.SymLean.Numerics.PackedRowNear

/-!
# What a row program for the residual of a stored odd field has to prove

## Motivation

The bounds (4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) need integrals
of the residuals `L_Ū Φ - λ Φ - ∇p` of the stored odd inverse fields, over the ball and over
its complement. A rule for such an integral takes, at each of its nodes `β`, the coefficients in
`θ` of the three components of the weighted residual. A kernel program produces them as three
integers. Which proposition about these three integers does a rule take as its hypothesis, and
the program prove?

## The idea

The weighted residual of a stored odd field `B` at a profile `A` is the table
`B.rawResidualTrig A lam k` in `(β, θ)`. At a fixed `β` a table is a trigonometric polynomial
in `θ`, with the two Laurent rows `cosLaurentRowθ`, `sinLaurentRowθ` on any window `T` past its
degree (`TrigPoly2.eval_eq_laurentCos_add_laurentSin`). The components of a velocity have a
parity in `θ`: the radial one is a cosine series, the polar and the azimuthal one are sine
series. `velocityLaurentRow` picks the row that carries the component.

`VelocityRowsNear` asks that each of three integers is a packed row near that row of its table
(`CAS.Numerics.PackedRowNear`): a row `zPack W (2T + 1) c` of integers that vanish off the
slots of a given parity, with a bound of `∑ |c q|`, and with `∑ |c q / σ - row q| ≤ ε`. The
program and the rules meet at this proposition and at nothing else: a rule never unfolds the
program, and the program is free in how it computes.

## Main results

* `velocityLaurentRow` (all triples of tables, all `β`, all windows): the Laurent row of the
  component `k`: the cosine row for `k = 0`, the sine row for `k = 1, 2`.
* `VelocityRowsNear` (all triples of tables, all slot widths, windows, scales, caps, parities):
  three packed rows near the rows of three tables at `β`.
* `residualSlotParity`, `ResidualRowsNear` (all stored odd fields `B`, all profiles `A`, all
  `λ`, all `β`): the case of the tables `B.rawResidualTrig A lam` on the window
  `2L + 2K + 1`, where the occupied slots are the even ones for the radial and the polar
  component and the odd ones for the azimuthal component.

## Relations

`PDE.Analysis.TrigPoly2.cosLaurentRowθ`, `sinLaurentRowθ` (staged,
`Upstream/PDEAtlas/Analysis/SpecialFunctions/Trigonometric/TrigPoly2Rows.lean`);
`CAS.Numerics.PackedRowNear` (staged, `Upstream/SymLean/Numerics/PackedRowNear.lean`);
`Eigenpair.CandidateCoefficients.rawResidualTrig` (`Exact/Odd/ResidualTable.lean`). The
proposition of the even family for (4.77) is `November.OpRowsNear`
(`ExactCert/OperatorRows/RowBound.lean`), for one record and five rows; this one is stated for
every program, since the rules of (4.78) and (4.87) are written against it before the program
is proved.

## What stays open

No program is shown to satisfy `ResidualRowsNear` here: that is the soundness of the row
program of this folder. That the other Laurent row of each component of the residual table is
zero (the sine row of the radial component, the cosine rows of the other two) is not stated
here; it follows from the parities of the table in `θ`
(`rawResidualTrig_parityAtθ_zero`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact.OddPrograms

open PDE.Analysis PDE.Analysis.TrigPoly2 CAS.Numerics
open NavierStokes.SpectralProfile

variable {Nβ Nθ : ℕ}

/-- The Laurent row on the window `T` that carries the component `k` of three tables with the
parities in `θ` of a velocity, at `β`: the cosine row of the radial table (`k = 0`), the sine
row of the polar and of the azimuthal table (`k = 1, 2`). -/
def velocityLaurentRow (p : Fin 3 → TrigPoly2 Nβ Nθ ℝ) (β : ℝ) (T : ℕ) (k : Fin 3) : ℕ → ℝ :=
  if k = 0 then (p k).cosLaurentRowθ (trigModes β) T else (p k).sinLaurentRowθ (trigModes β) T

/-- **Three packed rows near the rows of three tables at `β`.** For each component `k` the
integer `X k` is a packed row of `2T + 1` integers in slots of width `W` that vanish off the
slots of parity `π k`, have absolute values that add up to at most `cap`, and over the scale
`σ` are within `ε`, in the sum of absolute values, of the Laurent row of the table `p k` at `β`
on the window `T`. -/
def VelocityRowsNear (W T : ℕ) (σ : ℝ) (π : Fin 3 → ℕ) (cap : ℕ) (X : Fin 3 → ℤ)
    (p : Fin 3 → TrigPoly2 Nβ Nθ ℝ) (β ε : ℝ) : Prop :=
  ∀ k, PackedRowNear W (2 * T + 1) σ (π k) cap (X k) (velocityLaurentRow p β T k) ε

/-- The parity of the occupied slots of the row of the component `k` of the residual of an odd
field on the window `2L + 2K + 1`: the radial and the polar component have odd frequencies in
`θ`, at even slots of this odd window, and the azimuthal component has even frequencies, at odd
slots. -/
def residualSlotParity (k : Fin 3) : ℕ := if k = 2 then 1 else 0

variable {M L N K : ℕ}

/-- **The rows of a program near the rows of the residual table of a stored odd field.** The
three integers `X k` are packed rows, in slots of width `W`, near the Laurent rows at `β` of
the tables `B.rawResidualTrig A lam k` of the weighted residual `L_A v - λ v - ∇q` of the
stored odd field `B` at the profile `A`, on the window `2L + 2K + 1`, over the scale `σ`, within
`ε` in the sum of absolute values, with sums of absolute values at most `cap`. The degrees
`Nβ`, `Nθ` of the table are free; its rows do not depend on them past
`Nβ ≥ 2N + 2M + 7`, `Nθ ≥ 2K + 2L + 1`. -/
def ResidualRowsNear (Nβ Nθ W : ℕ) (σ : ℝ) (cap : ℕ) (X : Fin 3 → ℤ)
    (B : Eigenpair.CandidateCoefficients M L) (A : SpectralProfile.CandidateCoefficients N K)
    (lam β ε : ℝ) : Prop :=
  VelocityRowsNear W (2 * L + 2 * K + 1) σ residualSlotParity cap X
    (fun k ↦ (B.rawResidualTrig A lam k : TrigPoly2 Nβ Nθ ℝ)) β ε

/-- Three packed rows near the rows of three tables stay near them with a larger cap and a
larger distance. -/
theorem VelocityRowsNear.mono {W T cap cap' : ℕ} {σ β ε ε' : ℝ} {π : Fin 3 → ℕ} {X : Fin 3 → ℤ}
    {p : Fin 3 → TrigPoly2 Nβ Nθ ℝ} (h : VelocityRowsNear W T σ π cap X p β ε)
    (hcap : cap ≤ cap') (hε : ε ≤ ε') : VelocityRowsNear W T σ π cap' X p β ε' :=
  fun k ↦ (h k).mono hcap hε

end NavierStokes.Nonuniqueness.Exact.OddPrograms
