/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.InverseResidual.OperatorExprs
public import NavierStokes.Nonuniqueness.Exact.InverseResidual.OperatorRows
public import NavierStokes.Nonuniqueness.Determinant.ResidualExactProducts
public import Upstream.PDEAtlas.Analysis.SpecialFunctions.Trigonometric.LaurentRowExpr

/-!
# The row expressions of the operator at the exact leaves are the velocity rows

## Motivation

The certificate of the operator part of (4.77) of arXiv:2509.25116v3 (p. 43) evaluates three row
expressions (`velExpr0`, `velExpr1`, `velExpr2`) at integer leaves. Which real rows are the
entries of these expressions at the exact leaves, and how far are the entries at perturbed
leaves from them?

## The idea

At the exact leaves (the series of the field, the series of the profile, the row of `2 cos θ`
and the rows of the table, at a fixed `β`) and the exact scalars (`s sin β cos β`, `s cos β`,
`-1`, `2`, `s cos β / 2`), each building block of the expressions is a row operation of level
8: `widenE` is `widenRow`, `prodE` is `prodRow`, and `prodCosE` is twice `prodCosRow` of the
field series and of `cos θ` times the profile series, because the row `(1, 0, 1)` of `2 cos θ`
is twice level 8's row of `cos θ`. Level 8's rows carry the factors `sin β cos β / s` and
`cos β / s`, so the entries of the expressions are `s²` times the entries of the velocity rows
less the table, slot by slot, for `s ≠ 0`. The distance to the entries at perturbed leaves is
then the general perturbation bound of row expressions.

## Main results

* `coeff_widenE`, `coeff_prodE`, `coeff_prodCosE` (all length functions with the window lengths
  at the leaves used, all leaves and scalars): the three building blocks as `widenRow`,
  `prodRow`, `prodCosRow`.
* `twoCosRow`, `twoCosRow_eq`, `prodCosRow_twoCos`: the row of `2 cos θ`.
* `opLeaves`, `opScalars`: the exact leaves and scalars of an even field `B`, a profile `A` and
  table coefficients `c` at `β`.
* `coeff_velExpr0`, `coeff_velExpr1`, `coeff_velExpr2` (all profiles, all even fields with a
  nonzero scale, all table coefficients with the angular length of the field, all `β`, all
  slots): the entries of the expressions at the exact leaves are `B.scale ^ 2` times
  `EvenResidual.evVelRow B A (tableLaurentRow c) k β`.
* `abs_evVelRow_zero_sub_le`, `abs_evVelRow_one_sub_le`, `abs_evVelRow_two_sub_le` (the same
  scope, all perturbed leaves and scalars): `B.scale ^ 2` times an entry of a velocity row is
  within `RowExpr.err` of the entry of the expression at the perturbed leaves.

## Relations

`velExpr0`, `velExpr1`, `velExpr2`, `prodE`, `prodCosE`, `widenE`, `opLeafLen`
(`Exact/InverseResidual/OperatorExprs.lean`); `RowExpr.coeff`, `RowExpr.err`,
`RowExpr.abs_coeff_sub_le` (`Upstream/SymLean/Numerics/RowExpr.lean`);
`coeff_mul_eq_laurentConv`, `coeff_mul_leaf_eq_laurentConv`, `coeff_shift_eq_laurentShift`,
`coeff_shift_leaf_eq_laurentShift`, `laurentConv_congr`, `RowExpr.coeff_add`,
`RowExpr.coeff_smul` (`Upstream/PDEAtlas/Analysis/SpecialFunctions/Trigonometric/
LaurentRowExpr.lean`); `tableLaurentRow` (`Exact/InverseResidual/OperatorRows.lean`);
`EvenResidual.evVelRow`, `evLaurentRow` (`EvenResidual/NodeSums.lean`); `evResidualRow0`,
`evResidualRow1`, `evResidualRow2`, `evFieldU`, `evFieldW`, `evFieldDθ`, `evFieldQ`, `evFieldF`
(`EvenResidual/ResidualLaurent.lean`); `profU`, `profW`, `profDθ`, `profQ`, `profCos`,
`profCosQ`, `prodRow`, `prodCosRow`, `widenRow`, `cosRow` (`Determinant/ResidualLaurent.lean`);
`laurentShift_smul`, `laurentConv_smul_right` (`Determinant/ResidualExactProducts.lean`).
The distances of the leaves themselves are in `Exact/InverseResidual/OperatorSeriesNear.lean`.

## What stays open

The pressure rows `evPressRow0`, `evPressRow1` are not row expressions here. The leaves of the
perturbed family and their sizes are hypotheses: they come from the kernel program.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact.InverseResidual

open PDE.Analysis CAS.Numerics Finset
open NavierStokes.SpectralProfile (CandidateCoefficients)
open NavierStokes.Nonuniqueness.FiniteRank (DecayingCoefficients)
open NavierStokes.Nonuniqueness.Determinant (prodRow prodCosRow widenRow cosRow profU profW
  profDθ profQ profCos profCosQ laurentShift_smul laurentConv_smul_right)
open NavierStokes.Nonuniqueness.EvenResidual

/-! ### The three building blocks at leaves with the window lengths -/

/-- A row of `4X + 1` slots is a row on the window `2X`. -/
theorem four_mul_add_one (X : ℕ) : 4 * X + 1 = 2 * (2 * X) + 1 := by omega

section Blocks

variable (n : ℕ → ℕ) (ρ : ℕ → ℕ → ℝ) (ζ : ℕ → ℝ) (L K : ℕ)

/-- **The block `widenE` is level 8's `widenRow`**, for a leaf with the `4L + 1` slots of the
window `2L`. -/
theorem coeff_widenE {f : ℕ} (hf : n f = 2 * (2 * L) + 1) :
    RowExpr.coeff n ρ ζ (widenE K f) = widenRow L K (ρ f) := by
  unfold widenE widenRow
  exact coeff_shift_leaf_eq_laurentShift n ρ ζ f hf (2 * K + 1)

/-- **The block `prodE` is level 8's `prodRow`**, for a first leaf on the window `2L` and a
second leaf on the window `2K`. -/
theorem coeff_prodE {f p : ℕ} (hf : n f = 2 * (2 * L) + 1) (hp : n p = 2 * (2 * K) + 1) :
    RowExpr.coeff n ρ ζ (prodE f p) = prodRow L K (ρ f) (ρ p) := by
  have hlen : RowExpr.len n (.mul (.leaf f) (.leaf p) : RowExpr ℕ ℕ) ≤
      2 * (2 * L + 2 * K) + 1 := by
    change n f + n p - 1 ≤ 2 * (2 * L + 2 * K) + 1
    omega
  unfold prodE prodRow
  rw [coeff_shift_eq_laurentShift n ρ ζ (.mul (.leaf f) (.leaf p)) hlen 1,
    coeff_mul_leaf_eq_laurentConv n ρ ζ f p hf hp]

/-- **The block `prodCosE` is level 8's `prodCosRow`** of the first leaf and of the convolution
of the second leaf with the leaf `23`, for a first leaf on the window `2L`, a second leaf on the
window `2K` and a leaf `23` of three slots. -/
theorem coeff_prodCosE {f p : ℕ} (hf : n f = 2 * (2 * L) + 1) (hp : n p = 2 * (2 * K) + 1)
    (h23 : n 23 = 2 * 1 + 1) :
    RowExpr.coeff n ρ ζ (prodCosE f p) =
      prodCosRow L K (ρ f) (laurentConv (2 * K) 1 (ρ p) (ρ 23)) := by
  have hlen : RowExpr.len n (.mul (.leaf p) (.leaf 23) : RowExpr ℕ ℕ) =
      2 * (2 * K + 1) + 1 := by
    change n p + n 23 - 1 = 2 * (2 * K + 1) + 1
    omega
  unfold prodCosE prodCosRow
  rw [coeff_mul_eq_laurentConv n ρ ζ (.leaf f) (.mul (.leaf p) (.leaf 23)) hf hlen,
    coeff_mul_leaf_eq_laurentConv n ρ ζ p 23 hp h23]
  exact laurentConv_congr
    (fun i hi ↦ RowExpr.coeff_leaf_of_lt n ρ ζ f (lt_of_lt_of_eq hi hf.symm)) fun _ _ ↦ rfl

end Blocks

/-! ### The row of `2 cos θ` -/

/-- The row of `2 cos θ` on the window `1`: the entries `1, 0, 1`. -/
def twoCosRow (i : ℕ) : ℝ := if i = 0 ∨ i = 2 then 1 else 0

/-- The row of `2 cos θ` is twice level 8's row of `cos θ`. -/
theorem twoCosRow_eq : twoCosRow = (2 : ℝ) • cosRow := by
  funext i
  rw [Pi.smul_apply, smul_eq_mul]
  unfold twoCosRow cosRow cosLaurent
  rw [ite_eq_right (show ¬ (1 : ℕ) = 0 by omega)]
  by_cases h : i = 0 ∨ i = 2
  · rw [ite_eq_left h, ite_eq_left (show i = 1 + 1 ∨ i + 1 = 1 by omega)]
    norm_num
  · rw [ite_eq_right h, ite_eq_right (show ¬ (i = 1 + 1 ∨ i + 1 = 1) by omega), mul_zero]

/-- A product with `2 cos θ` times a profile series is twice level 8's product with `cos θ`
times the profile series. -/
theorem prodCosRow_twoCos (L K : ℕ) (f p : ℕ → ℝ) :
    prodCosRow L K f (laurentConv (2 * K) 1 p twoCosRow) =
      (2 : ℝ) • prodCosRow L K f (laurentConv (2 * K) 1 p cosRow) := by
  unfold prodCosRow
  rw [twoCosRow_eq, laurentConv_smul_right, laurentConv_smul_right]

/-- Widening commutes with a multiple of the row, slot by slot. -/
theorem widenRow_smul_apply (L K : ℕ) (x : ℝ) (f : ℕ → ℝ) (q : ℕ) :
    widenRow L K (x • f) q = x * widenRow L K f q := by
  unfold widenRow
  rw [laurentShift_smul, Pi.smul_apply, smul_eq_mul]

/-! ### The exact leaves and scalars -/

variable {M L N K Kt : ℕ} (B : DecayingCoefficients M L) (A : CandidateCoefficients N K)
  (c : Fin 3 → Fin (Kt + 1) → Fin L → ℝ)

/-- **The exact leaves** of the row expressions of the operator of the even field `B` at the
profile `A` less the table with the coefficients `c`, at `β`: `0, 1, 2` are `B.scale ^ 2` times
the field-only parts, `3` to `12` the series of the field, `13` to `22` the series of the
profile, `23` the row of `2 cos θ`, and `24, 25, 26` are `B.scale ^ 2` times the rows of the
table. -/
def opLeaves (β : ℝ) : ℕ → ℕ → ℝ
  | 0 => B.scale ^ 2 • evFieldF B 0 β
  | 1 => B.scale ^ 2 • evFieldF B 1 β
  | 2 => B.scale ^ 2 • evFieldF B 2 β
  | 3 => evFieldU B 0 β
  | 4 => evFieldU B 1 β
  | 5 => evFieldU B 2 β
  | 6 => evFieldW B 0 β
  | 7 => evFieldW B 1 β
  | 8 => evFieldW B 2 β
  | 9 => evFieldDθ B 0 β
  | 10 => evFieldDθ B 1 β
  | 11 => evFieldDθ B 2 β
  | 12 => evFieldQ B β
  | 13 => profU A 0 β
  | 14 => profU A 1 β
  | 15 => profU A 2 β
  | 16 => profW A 0 β
  | 17 => profW A 1 β
  | 18 => profW A 2 β
  | 19 => profDθ A 0 β
  | 20 => profDθ A 1 β
  | 21 => profDθ A 2 β
  | 22 => profQ A β
  | 23 => twoCosRow
  | 24 => B.scale ^ 2 • tableLaurentRow c 0 β
  | 25 => B.scale ^ 2 • tableLaurentRow c 1 β
  | 26 => B.scale ^ 2 • tableLaurentRow c 2 β
  | _ => 0

/-- **The exact scalars** of the row expressions at the scale `s` and at `β`: `s sin β cos β`,
`s cos β`, `-1`, `2` and `s cos β / 2`. -/
def opScalars (s β : ℝ) : ℕ → ℝ
  | 0 => s * Real.sin β * Real.cos β
  | 1 => s * Real.cos β
  | 2 => -1
  | 3 => 2
  | 4 => s * Real.cos β / 2
  | _ => 0

/-- The scalar `0` is `s sin β cos β`. -/
theorem opScalars_zero (s β : ℝ) : opScalars s β 0 = s * Real.sin β * Real.cos β := rfl

/-- The scalar `1` is `s cos β`. -/
theorem opScalars_one (s β : ℝ) : opScalars s β 1 = s * Real.cos β := rfl

/-- The scalar `2` is `-1`. -/
theorem opScalars_two (s β : ℝ) : opScalars s β 2 = -1 := rfl

/-- The scalar `3` is `2`. -/
theorem opScalars_three (s β : ℝ) : opScalars s β 3 = 2 := rfl

/-- The scalar `4` is `s cos β / 2`. -/
theorem opScalars_four (s β : ℝ) : opScalars s β 4 = s * Real.cos β / 2 := rfl

/-- The block `widenE K f` at the exact leaves, for a leaf `f` on the window `2L`. -/
theorem opCoeff_widenE (β : ℝ) (f : ℕ) (hf : opLeafLen L K f = 2 * (2 * L) + 1) :
    RowExpr.coeff (opLeafLen L K) (opLeaves B A c β) (opScalars B.scale β) (widenE K f) =
      widenRow L K (opLeaves B A c β f) :=
  coeff_widenE (opLeafLen L K) (opLeaves B A c β) (opScalars B.scale β) L K hf

/-- The block `prodE f p` at the exact leaves, for a leaf `f` on the window `2L` and a leaf `p`
on the window `2K`. -/
theorem opCoeff_prodE (β : ℝ) (f p : ℕ) (hf : opLeafLen L K f = 2 * (2 * L) + 1)
    (hp : opLeafLen L K p = 2 * (2 * K) + 1) :
    RowExpr.coeff (opLeafLen L K) (opLeaves B A c β) (opScalars B.scale β) (prodE f p) =
      prodRow L K (opLeaves B A c β f) (opLeaves B A c β p) :=
  coeff_prodE (opLeafLen L K) (opLeaves B A c β) (opScalars B.scale β) L K hf hp

/-- The block `prodCosE f p` at the exact leaves is twice level 8's `prodCosRow` of the leaf
`f` and of `cos θ` times the leaf `p`. -/
theorem opCoeff_prodCosE (β : ℝ) (f p : ℕ) (hf : opLeafLen L K f = 2 * (2 * L) + 1)
    (hp : opLeafLen L K p = 2 * (2 * K) + 1) :
    RowExpr.coeff (opLeafLen L K) (opLeaves B A c β) (opScalars B.scale β) (prodCosE f p) =
      (2 : ℝ) • prodCosRow L K (opLeaves B A c β f)
        (laurentConv (2 * K) 1 (opLeaves B A c β p) cosRow) :=
  (coeff_prodCosE (opLeafLen L K) (opLeaves B A c β) (opScalars B.scale β) L K hf hp rfl).trans
    (prodCosRow_twoCos L K (opLeaves B A c β f) (opLeaves B A c β p))

/-! ### The velocity rows less the table -/

/-- The velocity row less a table, slot by slot. -/
theorem evVelRow_apply (pr : Fin 3 → ℝ → ℕ → ℝ) (k : Fin 3) (β : ℝ) (q : ℕ) :
    evVelRow B A pr k β q = evLaurentRow B A k β q + -1 * widenRow L K (pr k β) q := rfl

/-- The velocity row of the radial component is level 8's `evResidualRow0`. -/
theorem evLaurentRow_zero (β : ℝ) : evLaurentRow B A 0 β = evResidualRow0 B A β := rfl

/-- The velocity row of the polar component is level 8's `evResidualRow1`. -/
theorem evLaurentRow_one (β : ℝ) : evLaurentRow B A 1 β = evResidualRow1 B A β := rfl

/-- The velocity row of the azimuthal component is level 8's `evResidualRow2`. -/
theorem evLaurentRow_two (β : ℝ) : evLaurentRow B A 2 β = evResidualRow2 B A β := rfl

/-- **The radial expression at the exact leaves**: every entry of `velExpr0 K` at the exact
leaves and scalars is `B.scale ^ 2` times the entry of the radial velocity row less the table,
for a field with a nonzero scale. -/
theorem coeff_velExpr0 (hs : B.scale ≠ 0) (β : ℝ) (q : ℕ) :
    RowExpr.coeff (opLeafLen L K) (opLeaves B A c β) (opScalars B.scale β) (velExpr0 K) q =
      B.scale ^ 2 * evVelRow B A (tableLaurentRow c) 0 β q := by
  have hL := four_mul_add_one L
  have hK := four_mul_add_one K
  have e0 : RowExpr.coeff (opLeafLen L K) (opLeaves B A c β) (opScalars B.scale β)
      (widenE K 0) = widenRow L K (B.scale ^ 2 • evFieldF B 0 β) :=
    opCoeff_widenE B A c β 0 hL
  have e1 : RowExpr.coeff (opLeafLen L K) (opLeaves B A c β) (opScalars B.scale β)
      (prodE 6 13) = prodRow L K (evFieldW B 0 β) (profU A 0 β) :=
    opCoeff_prodE B A c β 6 13 hL hK
  have e2 : RowExpr.coeff (opLeafLen L K) (opLeaves B A c β) (opScalars B.scale β)
      (prodE 9 14) = prodRow L K (evFieldDθ B 0 β) (profU A 1 β) :=
    opCoeff_prodE B A c β 9 14 hL hK
  have e3 : RowExpr.coeff (opLeafLen L K) (opLeaves B A c β) (opScalars B.scale β)
      (prodE 4 14) = prodRow L K (evFieldU B 1 β) (profU A 1 β) :=
    opCoeff_prodE B A c β 4 14 hL hK
  have e4 : RowExpr.coeff (opLeafLen L K) (opLeaves B A c β) (opScalars B.scale β)
      (prodE 5 15) = prodRow L K (evFieldU B 2 β) (profU A 2 β) :=
    opCoeff_prodE B A c β 5 15 hL hK
  have e5 : RowExpr.coeff (opLeafLen L K) (opLeaves B A c β) (opScalars B.scale β)
      (prodE 3 16) = prodRow L K (evFieldU B 0 β) (profW A 0 β) :=
    opCoeff_prodE B A c β 3 16 hL hK
  have e6 : RowExpr.coeff (opLeafLen L K) (opLeaves B A c β) (opScalars B.scale β)
      (prodE 4 19) = prodRow L K (evFieldU B 1 β) (profDθ A 0 β) :=
    opCoeff_prodE B A c β 4 19 hL hK
  have e7 : RowExpr.coeff (opLeafLen L K) (opLeaves B A c β) (opScalars B.scale β)
      (widenE K 24) = widenRow L K (B.scale ^ 2 • tableLaurentRow c 0 β) :=
    opCoeff_widenE B A c β 24 hL
  unfold velExpr0
  simp only [RowExpr.coeff_add, RowExpr.coeff_smul]
  rw [e0, e1, e2, e3, e4, e5, e6, e7, widenRow_smul_apply, widenRow_smul_apply, evVelRow_apply,
    evLaurentRow_zero]
  simp only [opScalars_zero, opScalars_one, opScalars_two, opScalars_three, evResidualRow0,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  field_simp

/-- **The polar expression at the exact leaves**: every entry of `velExpr1 K` at the exact
leaves and scalars is `B.scale ^ 2` times the entry of the polar velocity row less the table,
for a field with a nonzero scale. -/
theorem coeff_velExpr1 (hs : B.scale ≠ 0) (β : ℝ) (q : ℕ) :
    RowExpr.coeff (opLeafLen L K) (opLeaves B A c β) (opScalars B.scale β) (velExpr1 K) q =
      B.scale ^ 2 * evVelRow B A (tableLaurentRow c) 1 β q := by
  have hL := four_mul_add_one L
  have hK := four_mul_add_one K
  have e0 : RowExpr.coeff (opLeafLen L K) (opLeaves B A c β) (opScalars B.scale β)
      (widenE K 1) = widenRow L K (B.scale ^ 2 • evFieldF B 1 β) :=
    opCoeff_widenE B A c β 1 hL
  have e1 : RowExpr.coeff (opLeafLen L K) (opLeaves B A c β) (opScalars B.scale β)
      (prodE 7 13) = prodRow L K (evFieldW B 1 β) (profU A 0 β) :=
    opCoeff_prodE B A c β 7 13 hL hK
  have e2 : RowExpr.coeff (opLeafLen L K) (opLeaves B A c β) (opScalars B.scale β)
      (prodE 10 14) = prodRow L K (evFieldDθ B 1 β) (profU A 1 β) :=
    opCoeff_prodE B A c β 10 14 hL hK
  have e3 : RowExpr.coeff (opLeafLen L K) (opLeaves B A c β) (opScalars B.scale β)
      (prodE 3 14) = prodRow L K (evFieldU B 0 β) (profU A 1 β) :=
    opCoeff_prodE B A c β 3 14 hL hK
  have e4 : RowExpr.coeff (opLeafLen L K) (opLeaves B A c β) (opScalars B.scale β)
      (prodCosE 12 15) = (2 : ℝ) • prodCosRow L K (evFieldQ B β) (profCos A 2 β) :=
    opCoeff_prodCosE B A c β 12 15 hL hK
  have e5 : RowExpr.coeff (opLeafLen L K) (opLeaves B A c β) (opScalars B.scale β)
      (prodE 3 17) = prodRow L K (evFieldU B 0 β) (profW A 1 β) :=
    opCoeff_prodE B A c β 3 17 hL hK
  have e6 : RowExpr.coeff (opLeafLen L K) (opLeaves B A c β) (opScalars B.scale β)
      (prodE 4 20) = prodRow L K (evFieldU B 1 β) (profDθ A 1 β) :=
    opCoeff_prodE B A c β 4 20 hL hK
  have e7 : RowExpr.coeff (opLeafLen L K) (opLeaves B A c β) (opScalars B.scale β)
      (prodE 4 13) = prodRow L K (evFieldU B 1 β) (profU A 0 β) :=
    opCoeff_prodE B A c β 4 13 hL hK
  have e8 : RowExpr.coeff (opLeafLen L K) (opLeaves B A c β) (opScalars B.scale β)
      (prodCosE 5 22) = (2 : ℝ) • prodCosRow L K (evFieldU B 2 β) (profCosQ A β) :=
    opCoeff_prodCosE B A c β 5 22 hL hK
  have e9 : RowExpr.coeff (opLeafLen L K) (opLeaves B A c β) (opScalars B.scale β)
      (widenE K 25) = widenRow L K (B.scale ^ 2 • tableLaurentRow c 1 β) :=
    opCoeff_widenE B A c β 25 hL
  unfold velExpr1
  simp only [RowExpr.coeff_add, RowExpr.coeff_smul]
  rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, widenRow_smul_apply, widenRow_smul_apply,
    evVelRow_apply, evLaurentRow_one]
  simp only [opScalars_zero, opScalars_one, opScalars_two, opScalars_four, evResidualRow1,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  field_simp

/-- **The azimuthal expression at the exact leaves**: every entry of `velExpr2 K` at the exact
leaves and scalars is `B.scale ^ 2` times the entry of the azimuthal velocity row less the
table, for a field with a nonzero scale. -/
theorem coeff_velExpr2 (hs : B.scale ≠ 0) (β : ℝ) (q : ℕ) :
    RowExpr.coeff (opLeafLen L K) (opLeaves B A c β) (opScalars B.scale β) (velExpr2 K) q =
      B.scale ^ 2 * evVelRow B A (tableLaurentRow c) 2 β q := by
  have hL := four_mul_add_one L
  have hK := four_mul_add_one K
  have e0 : RowExpr.coeff (opLeafLen L K) (opLeaves B A c β) (opScalars B.scale β)
      (widenE K 2) = widenRow L K (B.scale ^ 2 • evFieldF B 2 β) :=
    opCoeff_widenE B A c β 2 hL
  have e1 : RowExpr.coeff (opLeafLen L K) (opLeaves B A c β) (opScalars B.scale β)
      (prodE 8 13) = prodRow L K (evFieldW B 2 β) (profU A 0 β) :=
    opCoeff_prodE B A c β 8 13 hL hK
  have e2 : RowExpr.coeff (opLeafLen L K) (opLeaves B A c β) (opScalars B.scale β)
      (prodE 11 14) = prodRow L K (evFieldDθ B 2 β) (profU A 1 β) :=
    opCoeff_prodE B A c β 11 14 hL hK
  have e3 : RowExpr.coeff (opLeafLen L K) (opLeaves B A c β) (opScalars B.scale β)
      (prodE 3 15) = prodRow L K (evFieldU B 0 β) (profU A 2 β) :=
    opCoeff_prodE B A c β 3 15 hL hK
  have e4 : RowExpr.coeff (opLeafLen L K) (opLeaves B A c β) (opScalars B.scale β)
      (prodCosE 4 22) = (2 : ℝ) • prodCosRow L K (evFieldU B 1 β) (profCosQ A β) :=
    opCoeff_prodCosE B A c β 4 22 hL hK
  have e5 : RowExpr.coeff (opLeafLen L K) (opLeaves B A c β) (opScalars B.scale β)
      (prodE 3 18) = prodRow L K (evFieldU B 0 β) (profW A 2 β) :=
    opCoeff_prodE B A c β 3 18 hL hK
  have e6 : RowExpr.coeff (opLeafLen L K) (opLeaves B A c β) (opScalars B.scale β)
      (prodE 4 21) = prodRow L K (evFieldU B 1 β) (profDθ A 2 β) :=
    opCoeff_prodE B A c β 4 21 hL hK
  have e7 : RowExpr.coeff (opLeafLen L K) (opLeaves B A c β) (opScalars B.scale β)
      (prodE 5 13) = prodRow L K (evFieldU B 2 β) (profU A 0 β) :=
    opCoeff_prodE B A c β 5 13 hL hK
  have e8 : RowExpr.coeff (opLeafLen L K) (opLeaves B A c β) (opScalars B.scale β)
      (prodCosE 12 14) = (2 : ℝ) • prodCosRow L K (evFieldQ B β) (profCos A 1 β) :=
    opCoeff_prodCosE B A c β 12 14 hL hK
  have e9 : RowExpr.coeff (opLeafLen L K) (opLeaves B A c β) (opScalars B.scale β)
      (widenE K 26) = widenRow L K (B.scale ^ 2 • tableLaurentRow c 2 β) :=
    opCoeff_widenE B A c β 26 hL
  unfold velExpr2
  simp only [RowExpr.coeff_add, RowExpr.coeff_smul]
  rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, widenRow_smul_apply, widenRow_smul_apply,
    evVelRow_apply, evLaurentRow_two]
  simp only [opScalars_zero, opScalars_one, opScalars_two, opScalars_four, evResidualRow2,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  field_simp

/-! ### The distance to the entries at perturbed leaves -/

section Perturbed

variable {ρ' : ℕ → ℕ → ℝ} {ζ' : ℕ → ℝ} {ε S δ Z : ℕ → ℝ} {β : ℝ}

/-- **The radial velocity row against the expression at perturbed leaves.** If the perturbed
leaves are entrywise within `ε i` of the exact leaves on their windows and have sizes at most
`S i`, and the perturbed scalars are within `δ k` of the exact scalars and at most `Z k` in
absolute value, then `B.scale ^ 2` times every entry of the radial velocity row less the table
is within `RowExpr.err` of the entry of `velExpr0 K` at the perturbed leaves. -/
theorem abs_evVelRow_zero_sub_le (hs : B.scale ≠ 0)
    (hρ : ∀ i, ∀ q < opLeafLen L K i, |opLeaves B A c β i q - ρ' i q| ≤ ε i)
    (hS : ∀ i, ∑ q ∈ range (opLeafLen L K i), |ρ' i q| ≤ S i)
    (hζ : ∀ k, |opScalars B.scale β k - ζ' k| ≤ δ k) (hZ : ∀ k, |ζ' k| ≤ Z k)
    (hε : ∀ i, 0 ≤ ε i) (q : ℕ) :
    |B.scale ^ 2 * evVelRow B A (tableLaurentRow c) 0 β q -
        RowExpr.coeff (opLeafLen L K) ρ' ζ' (velExpr0 K) q| ≤
      RowExpr.err (opLeafLen L K) ε S δ Z (velExpr0 K) := by
  rw [← coeff_velExpr0 B A c hs β q]
  exact RowExpr.abs_coeff_sub_le hρ hS hζ hZ hε (velExpr0 K) q

/-- **The polar velocity row against the expression at perturbed leaves**: as
`abs_evVelRow_zero_sub_le`, for `velExpr1 K`. -/
theorem abs_evVelRow_one_sub_le (hs : B.scale ≠ 0)
    (hρ : ∀ i, ∀ q < opLeafLen L K i, |opLeaves B A c β i q - ρ' i q| ≤ ε i)
    (hS : ∀ i, ∑ q ∈ range (opLeafLen L K i), |ρ' i q| ≤ S i)
    (hζ : ∀ k, |opScalars B.scale β k - ζ' k| ≤ δ k) (hZ : ∀ k, |ζ' k| ≤ Z k)
    (hε : ∀ i, 0 ≤ ε i) (q : ℕ) :
    |B.scale ^ 2 * evVelRow B A (tableLaurentRow c) 1 β q -
        RowExpr.coeff (opLeafLen L K) ρ' ζ' (velExpr1 K) q| ≤
      RowExpr.err (opLeafLen L K) ε S δ Z (velExpr1 K) := by
  rw [← coeff_velExpr1 B A c hs β q]
  exact RowExpr.abs_coeff_sub_le hρ hS hζ hZ hε (velExpr1 K) q

/-- **The azimuthal velocity row against the expression at perturbed leaves**: as
`abs_evVelRow_zero_sub_le`, for `velExpr2 K`. -/
theorem abs_evVelRow_two_sub_le (hs : B.scale ≠ 0)
    (hρ : ∀ i, ∀ q < opLeafLen L K i, |opLeaves B A c β i q - ρ' i q| ≤ ε i)
    (hS : ∀ i, ∑ q ∈ range (opLeafLen L K i), |ρ' i q| ≤ S i)
    (hζ : ∀ k, |opScalars B.scale β k - ζ' k| ≤ δ k) (hZ : ∀ k, |ζ' k| ≤ Z k)
    (hε : ∀ i, 0 ≤ ε i) (q : ℕ) :
    |B.scale ^ 2 * evVelRow B A (tableLaurentRow c) 2 β q -
        RowExpr.coeff (opLeafLen L K) ρ' ζ' (velExpr2 K) q| ≤
      RowExpr.err (opLeafLen L K) ε S δ Z (velExpr2 K) := by
  rw [← coeff_velExpr2 B A c hs β q]
  exact RowExpr.abs_coeff_sub_le hρ hS hζ hZ hε (velExpr2 K) q

end Perturbed

end NavierStokes.Nonuniqueness.Exact.InverseResidual
