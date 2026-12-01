/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Determinant.ResidualExactEval
public import NavierStokes.Nonuniqueness.Exact.InverseResidual.OperatorRowForms
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.Odd.EnergyRows
public import Upstream.PDEAtlas.Analysis.SpecialFunctions.Trigonometric.LaurentRowExpr

/-!
# The trigonometric series of a row expression

## Motivation

A row expression (`CAS.Numerics.RowExpr`) adds, multiplies and shifts rows of coefficients. If
every leaf is the coefficient row of a cosine series or of a sine series in `θ`, of which
series are the entries of the expression the coefficient row, and what is its value at `θ` in
terms of the values of the series of the leaves?

## The idea

A row on the window `T` carries the cosine series `laurentCos T` or the sine series
`laurentSin T`; `laurentEval b T` is one of the two, by a flag `b`, and `LaurentShape b T` is
the shape that the row of such a series has (symmetric for cosines, antisymmetric for sines).
The four product rules of PDEAtlas are one rule in this language: the convolution of a row of
the kind `b` and a row of the kind `b'` with its shape is a row of the kind `b == b'`, and its
series is the product of the two series, with the sign `-1` for two sine series
(`laurentEval_laurentConv`).

`IsSeries n w c ρ e b T` says that the expression `e` is built by these rules from leaves that
are rows of the kinds `c i` on the windows `w i`: a sum adds two series of one kind on one
window, a product has the sum of the windows, a shift by `d` slots moves a row to the window
`T + d`. One induction on this derivation proves that the entries of `e` have the shape of the
kind `b` on the window `T` and that their series is `RowExpr.seriesValue`: the expression
evaluated in the real numbers, with the values of the series of the leaves in the place of the
leaves and the sign `-1` at every product of two sine series.

## Main results

All for every index type of leaves and of scalars, all leaves and all scalars (scope: all).

* `laurentEval_add`, `laurentEval_smul`, `laurentSign`, `laurentEval_laurentConv`: sums,
  multiples and products of series of both kinds.
* `LaurentShape.congr`, `LaurentShape.add`, `LaurentShape.smul`, `LaurentShape.shift`,
  `LaurentShape.conv`: the shapes of these rows.
* `RowExpr.isCos`, `RowExpr.seriesValue`, `RowExpr.IsSeries`: the kind and the value of the
  series of an expression, and the derivations.
* `RowExpr.IsSeries.len_le`, `RowExpr.IsSeries.isCos_eq`,
  `RowExpr.IsSeries.laurentShape_coeff`, `RowExpr.IsSeries.laurentEval_coeff`: for a derived
  expression the entries fit `2T + 1` slots, the kind is the computed one, the entries have the
  shape of the kind, and their series at `θ` is `seriesValue` at the values of the leaves.

## Relations

`RowExpr`, `RowExpr.coeff`, `RowExpr.len` (`Upstream/SymLean/Numerics/RowExpr.lean`);
`coeff_mul_eq_laurentConv`, `coeff_shift_eq_laurentShift`, `RowExpr.coeff_add`,
`RowExpr.coeff_smul`, `RowExpr.coeff_leaf_of_lt`
(`Upstream/PDEAtlas/Analysis/SpecialFunctions/Trigonometric/LaurentRowExpr.lean`);
`laurentCos_mul_laurentCos` and its three companions, `IsLaurentSymm.conv` and its three
companions, `IsLaurentSymm.shift`, `IsLaurentAnti.shift` (PDEAtlas, `TrigLaurentProduct.lean`);
`OddCoefficients.laurentEval` (`Profile/FiniteRank/Odd/RowForms.lean`), `LaurentShape`
(`Profile/FiniteRank/Odd/EnergyRows.lean`), `Determinant.laurentEval_congr`
(`Determinant/ResidualExactEval.lean`), `InverseResidual.laurentEval_laurentShift`
(`Exact/InverseResidual/OperatorRowForms.lean`). `RowExpr.par` with `RowExpr.coeff_parity`
(`Upstream/SymLean/Numerics/RowExprParity.lean`) is the same induction for the parity of the
occupied slots. The first user is `Exact/OddPrograms/ExprValues.lean`: the values and the
shapes of the three velocity expressions `velExpr0`, `velExpr1`, `velExpr2` at any leaves.
The statements do not depend on the Navier-Stokes equations.

## What stays open

A product whose factors have fewer slots than their windows is not a rule of `IsSeries`:
`coeff_mul_eq_laurentConv` asks for factors of `2T + 1` and `2S + 1` slots, so a shifted row
cannot be a factor. The three expressions of the first user multiply leaves only.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank

open PDE.Analysis
open NavierStokes.Nonuniqueness.FiniteRank.OddCoefficients (laurentEval)

/-! ### Sums, multiples and products of series of both kinds -/

/-- The series of a sum of two rows is the sum of the two series, for cosine and for sine
series (all rows, all windows). -/
theorem laurentEval_add (b : Bool) (T : ℕ) (φ ψ : ℕ → ℝ) (θ : ℝ) :
    laurentEval b T (φ + ψ) θ = laurentEval b T φ θ + laurentEval b T ψ θ := by
  cases b
  · exact laurentSin_add T φ ψ θ
  · exact laurentCos_add T φ ψ θ

/-- The series of a multiple of a row is the multiple of the series, for cosine and for sine
series (all rows, all windows). -/
theorem laurentEval_smul (b : Bool) (T : ℕ) (c : ℝ) (φ : ℕ → ℝ) (θ : ℝ) :
    laurentEval b T (fun i ↦ c * φ i) θ = c * laurentEval b T φ θ := by
  cases b
  · exact laurentSin_smul T c φ θ
  · exact laurentCos_smul T c φ θ

/-- The sign of the product of two series of the kinds `b` and `b'` (`true` for a cosine
series): `-1` for two sine series, whose product is minus a cosine series, and `1` for the
three other pairs. -/
def laurentSign : Bool → Bool → ℝ
  | false, false => -1
  | false, true => 1
  | true, false => 1
  | true, true => 1

/-- **The series of a convolution is the product of the two series**, for the four pairs of
kinds at once (all rows `φ` on the window `T`, all rows `ψ` on the window `S` with the shape of
their kind `b'`). The convolution `laurentConv T S φ ψ` carries a series of the kind `b == b'`
on the window `T + S`, and its value is `laurentSign b b'` times the product of the series of
`φ` of the kind `b` and of the series of `ψ`. These are the four product rules of PDEAtlas;
the sign `-1` belongs to two sine series. -/
theorem laurentEval_laurentConv (b b' : Bool) {T S : ℕ} (φ : ℕ → ℝ) {ψ : ℕ → ℝ}
    (hψ : LaurentShape b' S ψ) (θ : ℝ) :
    laurentEval (b == b') (T + S) (laurentConv T S φ ψ) θ =
      laurentSign b b' * (laurentEval b T φ θ * laurentEval b' S ψ θ) := by
  -- the four pairs of kinds, in the order sine-sine, sine-cosine, cosine-sine, cosine-cosine
  cases b <;> cases b'
  · change laurentCos (T + S) (laurentConv T S φ ψ) θ =
      -1 * (laurentSin T φ θ * laurentSin S ψ θ)
    rw [laurentSin_mul_laurentSin φ (show IsLaurentAnti S ψ from hψ) θ, neg_one_mul, neg_neg]
  · change laurentSin (T + S) (laurentConv T S φ ψ) θ =
      1 * (laurentSin T φ θ * laurentCos S ψ θ)
    rw [laurentSin_mul_laurentCos φ (show IsLaurentSymm S ψ from hψ) θ, one_mul]
  · change laurentSin (T + S) (laurentConv T S φ ψ) θ =
      1 * (laurentCos T φ θ * laurentSin S ψ θ)
    rw [laurentCos_mul_laurentSin φ (show IsLaurentAnti S ψ from hψ) θ, one_mul]
  · change laurentCos (T + S) (laurentConv T S φ ψ) θ =
      1 * (laurentCos T φ θ * laurentCos S ψ θ)
    rw [laurentCos_mul_laurentCos φ (show IsLaurentSymm S ψ from hψ) θ, one_mul]

/-! ### The shapes of these rows -/

/-- A row that agrees on the window `2T + 1` with a row of the shape of a kind has that
shape. -/
theorem LaurentShape.congr {b : Bool} {T : ℕ} {φ ψ : ℕ → ℝ} (hφ : LaurentShape b T φ)
    (h : ∀ i < 2 * T + 1, φ i = ψ i) : LaurentShape b T ψ := by
  cases b
  · change IsLaurentAnti T ψ
    intro i hi
    rw [← h i hi, ← h (2 * T - i) (by omega)]
    exact (show IsLaurentAnti T φ from hφ) i hi
  · change IsLaurentSymm T ψ
    intro i hi
    rw [← h i hi, ← h (2 * T - i) (by omega)]
    exact (show IsLaurentSymm T φ from hφ) i hi

/-- The sum of two rows of the shape of one kind has that shape. -/
theorem LaurentShape.add {b : Bool} {T : ℕ} {φ ψ : ℕ → ℝ} (hφ : LaurentShape b T φ)
    (hψ : LaurentShape b T ψ) : LaurentShape b T (φ + ψ) := by
  cases b
  · exact (show IsLaurentAnti T φ from hφ).add (show IsLaurentAnti T ψ from hψ)
  · exact (show IsLaurentSymm T φ from hφ).add (show IsLaurentSymm T ψ from hψ)

/-- A multiple of a row of the shape of a kind has that shape. -/
theorem LaurentShape.smul {b : Bool} {T : ℕ} {φ : ℕ → ℝ} (hφ : LaurentShape b T φ) (c : ℝ) :
    LaurentShape b T (fun i ↦ c * φ i) := by
  cases b
  · exact (show IsLaurentAnti T φ from hφ).smul c
  · exact (show IsLaurentSymm T φ from hφ).smul c

/-- A row of the shape of a kind on the window `T`, moved up by `d` slots, has that shape on
the window `T + d`. -/
theorem LaurentShape.shift {b : Bool} {T : ℕ} {φ : ℕ → ℝ} (hφ : LaurentShape b T φ) (d : ℕ) :
    LaurentShape b (T + d) (laurentShift T d φ) := by
  cases b
  · exact (show IsLaurentAnti T φ from hφ).shift d
  · exact (show IsLaurentSymm T φ from hφ).shift d

/-- The convolution of a row of the shape of the kind `b` on the window `T` and a row of the
shape of the kind `b'` on the window `S` has the shape of the kind `b == b'` on the window
`T + S`: symmetric if the two kinds agree, antisymmetric otherwise. -/
theorem LaurentShape.conv {b b' : Bool} {T S : ℕ} {φ ψ : ℕ → ℝ} (hφ : LaurentShape b T φ)
    (hψ : LaurentShape b' S ψ) : LaurentShape (b == b') (T + S) (laurentConv T S φ ψ) := by
  cases b <;> cases b'
  · exact (show IsLaurentAnti T φ from hφ).conv (show IsLaurentAnti S ψ from hψ)
  · exact (show IsLaurentAnti T φ from hφ).conv_symm (show IsLaurentSymm S ψ from hψ)
  · exact (show IsLaurentSymm T φ from hφ).conv_anti (show IsLaurentAnti S ψ from hψ)
  · exact (show IsLaurentSymm T φ from hφ).conv (show IsLaurentSymm S ψ from hψ)

end NavierStokes.Nonuniqueness.FiniteRank

namespace CAS.Numerics.RowExpr

open PDE.Analysis
open NavierStokes.Nonuniqueness.FiniteRank (LaurentShape laurentSign laurentEval_add
  laurentEval_smul laurentEval_laurentConv)
open NavierStokes.Nonuniqueness.FiniteRank.OddCoefficients (laurentEval)
open NavierStokes.Nonuniqueness.Determinant (laurentEval_congr)
open NavierStokes.Nonuniqueness.Exact.InverseResidual (laurentEval_laurentShift)

variable {ι κ : Type}

/-! ### The entries of a sum and of a multiple, as rows -/

/-- The entries of a sum of two expressions, as a row: the sum of the two rows. -/
theorem coeff_add_eq (n : ι → ℕ) (ρ : ι → ℕ → ℝ) (ζ : κ → ℝ) (a b : RowExpr ι κ) :
    coeff n ρ ζ (.add a b) = coeff n ρ ζ a + coeff n ρ ζ b :=
  funext fun q ↦ coeff_add n ρ ζ a b q

/-- The entries of a multiple of an expression, as a row: the scalar times the row. -/
theorem coeff_smul_eq (n : ι → ℕ) (ρ : ι → ℕ → ℝ) (ζ : κ → ℝ) (k : κ) (a : RowExpr ι κ) :
    coeff n ρ ζ (.smul k a) = fun q ↦ ζ k * coeff n ρ ζ a q :=
  funext fun q ↦ coeff_smul n ρ ζ k a q

/-! ### The kind and the value of the series of an expression -/

/-- The kind of the series of an expression from the kinds `c i` of its leaves (`true` for a
cosine series, `false` for a sine series): a sum and a multiple have the kind of their first
term, a product of two series of one kind is a cosine series and a product of a cosine and a
sine series is a sine series, a shift keeps the kind. -/
def isCos (c : ι → Bool) : RowExpr ι κ → Bool
  | leaf i => c i
  | add a _ => isCos c a
  | smul _ a => isCos c a
  | mul a b => isCos c a == isCos c b
  | shift _ a => isCos c a

/-- The value of the series of an expression from the values `u i` of the series of its leaves
and the scalars `ζ`: the expression evaluated in the real numbers, with the sign `-1` at every
product of two sine series. A shift does not change the value. -/
def seriesValue (c : ι → Bool) (u : ι → ℝ) (ζ : κ → ℝ) : RowExpr ι κ → ℝ
  | leaf i => u i
  | add a b => seriesValue c u ζ a + seriesValue c u ζ b
  | smul k a => ζ k * seriesValue c u ζ a
  | mul a b => laurentSign (isCos c a) (isCos c b) * (seriesValue c u ζ a * seriesValue c u ζ b)
  | shift _ a => seriesValue c u ζ a

/-- `IsSeries n w c ρ e b T`: the expression `e`, at leaves `ρ i` of `n i` slots that are rows
of the kinds `c i` on the windows `w i`, is built so that its entries are the row of a series
of the kind `b` (`true` for cosines) on the window `T`. The rules: a leaf of `2 w i + 1` slots
with the shape of its kind; the sum of two series of one kind on one window; a multiple; the
product of two series whose factors have `2T + 1` and `2S + 1` slots, on the window `T + S`, a
cosine series if the two kinds agree; a series moved up by `d` slots, on the window `T + d`. -/
inductive IsSeries (n w : ι → ℕ) (c : ι → Bool) (ρ : ι → ℕ → ℝ) :
    RowExpr ι κ → Bool → ℕ → Prop
  /-- A leaf of `2 w i + 1` slots with the shape of its kind. -/
  | leaf (i : ι) (hn : n i = 2 * w i + 1) (hρ : LaurentShape (c i) (w i) (ρ i)) :
    IsSeries n w c ρ (.leaf i) (c i) (w i)
  /-- The sum of two series of one kind on one window. -/
  | add {a a' : RowExpr ι κ} {b : Bool} {T : ℕ} (ha : IsSeries n w c ρ a b T)
      (ha' : IsSeries n w c ρ a' b T) : IsSeries n w c ρ (.add a a') b T
  /-- A multiple of a series. -/
  | smul {a : RowExpr ι κ} {b : Bool} {T : ℕ} (ha : IsSeries n w c ρ a b T) (k : κ) :
    IsSeries n w c ρ (.smul k a) b T
  /-- The product of two series whose factors have `2T + 1` and `2S + 1` slots. -/
  | mul {a a' : RowExpr ι κ} {b b' : Bool} {T S : ℕ} (ha : IsSeries n w c ρ a b T)
      (ha' : IsSeries n w c ρ a' b' S) (la : len n a = 2 * T + 1)
      (la' : len n a' = 2 * S + 1) : IsSeries n w c ρ (.mul a a') (b == b') (T + S)
  /-- A series moved up by `d` slots, on the window `T + d`. -/
  | shift {a : RowExpr ι κ} {b : Bool} {T : ℕ} (ha : IsSeries n w c ρ a b T) (d : ℕ) :
    IsSeries n w c ρ (.shift d a) b (T + d)

variable {n w : ι → ℕ} {c : ι → Bool} {ρ : ι → ℕ → ℝ} {e : RowExpr ι κ} {b : Bool} {T : ℕ}

/-- A series of the kind `b` on the window `T` is a series of an equal kind on an equal
window. This adjusts the form of a kind or of a window after the rules have been applied. -/
theorem IsSeries.of_eq {b' : Bool} {T' : ℕ} (h : IsSeries n w c ρ e b T) (hb : b = b')
    (hT : T = T') : IsSeries n w c ρ e b' T' := by
  subst hb hT
  exact h

/-- The four statements about a derived expression, proved together by induction on the
derivation: the number of slots, the kind, the shape of the entries and the value of their
series. -/
private theorem IsSeries.spec (h : IsSeries n w c ρ e b T) (ζ : κ → ℝ) :
    len n e ≤ 2 * T + 1 ∧ isCos c e = b ∧ LaurentShape b T (coeff n ρ ζ e) ∧
      ∀ θ, laurentEval b T (coeff n ρ ζ e) θ =
        seriesValue c (fun i ↦ laurentEval (c i) (w i) (ρ i) θ) ζ e := by
  induction h with
  | leaf i hn hρ =>
    have hcut : ∀ q < 2 * w i + 1, ρ i q = coeff n ρ ζ (.leaf i) q := fun q hq ↦
      (coeff_leaf_of_lt n ρ ζ i (lt_of_lt_of_eq hq hn.symm)).symm
    exact ⟨hn.le, rfl, hρ.congr hcut, fun θ ↦
      (laurentEval_congr (b := c i) (T := w i) (f := ρ i) (g := coeff n ρ ζ (.leaf i))
        hcut θ).symm⟩
  | @add a a' b T _ _ iha iha' =>
    obtain ⟨la, rfl, sa, va⟩ := iha
    obtain ⟨la', -, sa', va'⟩ := iha'
    rw [coeff_add_eq]
    exact ⟨max_le la la', rfl, sa.add sa', fun θ ↦
      (laurentEval_add _ T _ _ θ).trans (congrArg₂ (· + ·) (va θ) (va' θ))⟩
  | @smul a b T _ k iha =>
    obtain ⟨la, rfl, sa, va⟩ := iha
    rw [coeff_smul_eq]
    exact ⟨la, rfl, sa.smul (ζ k), fun θ ↦
      (laurentEval_smul _ T (ζ k) _ θ).trans (congrArg (ζ k * ·) (va θ))⟩
  | @mul a a' b b' T S _ _ la la' iha iha' =>
    obtain ⟨-, rfl, sa, va⟩ := iha
    obtain ⟨-, rfl, sa', va'⟩ := iha'
    rw [coeff_mul_eq_laurentConv n ρ ζ a a' la la']
    refine ⟨?_, rfl, sa.conv sa', fun θ ↦
      (laurentEval_laurentConv _ _ (coeff n ρ ζ a) sa' θ).trans
        (congrArg₂ (fun x y ↦ laurentSign (isCos c a) (isCos c a') * (x * y)) (va θ) (va' θ))⟩
    change len n a + len n a' - 1 ≤ 2 * (T + S) + 1
    omega
  | @shift a b T _ d iha =>
    obtain ⟨la, rfl, sa, va⟩ := iha
    rw [coeff_shift_eq_laurentShift n ρ ζ a la d]
    refine ⟨?_, rfl, sa.shift d, fun θ ↦ (laurentEval_laurentShift _ T d _ θ).trans (va θ)⟩
    change len n a + d ≤ 2 * (T + d) + 1
    omega

/-- A derived expression of a series on the window `T` has at most `2T + 1` slots. -/
theorem IsSeries.len_le (h : IsSeries n w c ρ e b T) : len n e ≤ 2 * T + 1 :=
  (h.spec fun _ ↦ 0).1

/-- The kind of a derived expression is the kind computed from the kinds of its leaves. -/
theorem IsSeries.isCos_eq (h : IsSeries n w c ρ e b T) : isCos c e = b :=
  (h.spec fun _ ↦ 0).2.1

/-- **The entries of a derived expression have the shape of its kind**: for an expression
derived as a series of the kind `b` on the window `T`, at leaves with the shapes of their kinds
and for all scalars, the entries are symmetric on the window `T` for a cosine series and
antisymmetric for a sine series. -/
theorem IsSeries.laurentShape_coeff (h : IsSeries n w c ρ e b T) (ζ : κ → ℝ) :
    LaurentShape b T (coeff n ρ ζ e) :=
  (h.spec ζ).2.2.1

/-- **The series of the entries of a derived expression.** For an expression derived as a
series of the kind `b` on the window `T`, at leaves with the shapes of their kinds and for all
scalars, the series of the kind `b` of the entries on the window `T` has at every `θ` the value
`seriesValue` of the expression at the values of the series of the leaves. -/
theorem IsSeries.laurentEval_coeff (h : IsSeries n w c ρ e b T) (ζ : κ → ℝ) (θ : ℝ) :
    laurentEval b T (coeff n ρ ζ e) θ =
      seriesValue c (fun i ↦ laurentEval (c i) (w i) (ρ i) θ) ζ e :=
  (h.spec ζ).2.2.2 θ

end CAS.Numerics.RowExpr
