/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.OddForms
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.OddTableMaps
public import Upstream.PDEAtlas.Analysis.SpecialFunctions.Trigonometric.TrigPoly2FrequencyNorms

/-!
# The norms of the 29 factor tables of the stored odd field

## Motivation

The chain from the row checks to the residual of the stored eigenpair takes, for each of the 29
factor tables of the stored odd field, a bound of its `ℓ¹` norm (`EigenResidual.FactorChain`).
Which sum over the coefficients of the field bounds the norm of each table?

## The idea

Each factor table is a chain of derivatives and quotients of one of four base tables: the radial,
the polar and the swirl table of the columns `l ≥ 1` and the pressure table. A base table is a
sum of single modes. The radial table has the modes `sin ((2m+2)β) cos ((2j+1)θ)` with the
coefficient `x m l · c_{l,j}`, where `c_{l,j} ≥ 0` is the coefficient of `cos ((2j+1)θ)` in
`P_{2l+1}(cos θ)`. The polar table has the modes `sin ((2m+2)β) sin ((2j+1)θ)` with the
coefficient `x m l · (2j+1) c_{l,j}`. The swirl and the pressure table have the single modes
`sin ((2m+2)β) sin ((2l+2)θ)` and `sin ((2m+2)β) cos ((2l+1)θ)` with the coefficient `x m l`. A
chain with `a` maps in `β` and `b` maps in `θ` multiplies the norm of a single mode by at most
the power `a` of its frequency in `β` times the power `b` of its frequency in `θ`
(`PDE.Analysis.TrigPoly2.IsFrequencyOp`). So the norm of the image of a base table is at most
`∑_m ∑_l |x m l| (2m+2)^a W(l)` with `W(l) = ∑_j (2j+1)^b c_{l,j}` for the radial table, the same
with `b + 1` for the polar table, `(2l+2)^b` for the swirl and `(2l+1)^b` for the pressure. This
is one statement for each base table and every chain. The 29 tables are 29 instances, each in one
line.

## Main results

* `oddFreqWeight`, `oddAngularNorm`, `absWeightedSum` (definitions, for all sizes): the weights
  and the weighted sum.
* `angularConversion_nonneg` (scope: all `L`, `l`, `j`): the conversion coefficients of the odd
  layout are nonnegative.
* `l1Norm_apply_radialTable_le`, `l1Norm_apply_polarTable_le`, `l1Norm_apply_swirlTable_le`,
  `l1Norm_apply_pressureTable_le` (scope: all `M`, `L`, all arrays over a field with an algebra
  map to `ℝ`, all frequency operators): the norm of the image of a base table.
* `OddArray`, `eigenNormShape`, `oddNormSum`, `eigenTableNorm` (definitions, for all `M`, `L`):
  the array and the two exponents of each of the 29 factors, the bound of a shape, and the 29
  norms.
* `eigenTableNorm_le_oddNormSum` (scope: all `M`, `L`, all rational arrays, all `t < 29`): each of
  the 29 norms is at most the bound of its shape.

## Relations

The general statement is `IsFrequencyOp.l1Norm_apply_sum_le` with
`IsFrequencyOp.l1Norm_apply_monomial_le` (staged for PDEAtlas,
`Trigonometric/TrigPoly2FrequencyNorms`), and the chains are built with `isFrequencyOp_id` and
`IsFrequencyOp.dβ`, `dθ`, `divSinβ`, `divSinθ`, `divCosβ`. The numerators of the conversion
coefficients are `angularConversion_eq_numerator` (`EigenResidual.OddForms`).
`eigenTableNorm r p s q t` is, for each literal `t`, the norm in the hypotheses `hν` and `hΔ` of
`OddTables.Sound.abs_eigenExactVars_sub_eigenProgramVars_0` to `_28`
(`EigenResidual.FactorChain`), so `EigenResidual.FactorJoin` states them with it.
`EigenResidual.NormSums` turns the bounds into natural numbers that the kernel computes. Level 8
proves the bounds of the 26 factor tables of the profile one by one (`l1Norm_radial_le` and its
25 companions in `Profile/ResidualFactorNorms.lean`), and the certificate of (4.65) uses them
(`ExactCert/Residual/NormSums.lean`).

## What stays open

The weights are not sharp for a quotient followed by a derivative. The weights `W(l)` of the
radial and polar tables are sums over `j`; the Python mirror of the certificate
(`norm_bounds` in `generate-eigen-residual.py`) uses the larger numbers `(2l+1)^b ∑_j c_{l,j}` for
the radial table and `(2l+1)^b ∑_j (2j+1) c_{l,j}` for the polar table.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.EigenResidual

open PDE.Analysis PDE.Analysis.TrigPoly2 Finset NavierStokes.SpectralProfile

/-! ### The weights -/

/-- The power `e` of the frequency `2 n + c`, as a natural number. The modes of the stored odd
layout have the frequencies `2 m + 2` in `β`, `2 j + 1` in `θ` for the radial, the polar and the
pressure table, and `2 l + 2` in `θ` for the swirl table. -/
def oddFreqWeight (c e n : ℕ) : ℕ := (2 * n + c) ^ e

/-- The weighted norm `∑_j (2j+1)^e c_{l,j}` of the cosine series of `P_{2l+1}(cos θ)` with `L`
modes: `c_{l,j}` is the numerator `oddConversionNumerator L l j` over `2^(4L)`. -/
noncomputable def oddAngularNorm (L e l : ℕ) : ℝ :=
  ∑ j : Fin L, (oddFreqWeight 1 e j : ℝ) * ((oddConversionNumerator L l j : ℝ) / 2 ^ (4 * L))

/-- The weighted sum `∑_m ∑_l |x m l| wβ(m) wθ(l)` of the absolute values of an array `x` over a
field with an algebra map to `ℝ`; `|x m l|` is the absolute value of the image in `ℝ`. -/
noncomputable def absWeightedSum {R : Type} [Field R] [Algebra R ℝ] {M' L : ℕ}
    (x : Fin M' → Fin L → R) (wβ : ℕ → ℕ) (wθ : ℕ → ℝ) : ℝ :=
  ∑ m : Fin M', ∑ l : Fin L, |algebraMap R ℝ (x m l)| * ((wβ m : ℝ) * wθ l)

/-- The conversion coefficients of the odd layout are nonnegative, for all `l, j < L`: the
coefficient of `cos ((2j+1)θ)` in `P_{2l+1}(cos θ)` is a natural number over a power of four. -/
theorem angularConversion_nonneg {L : ℕ} (l j : Fin L) :
    0 ≤ Eigenpair.angularConversion L l j := by
  rw [Eigenpair.angularConversion, oddCosineCoefficient_eq]
  positivity

/-- The absolute value of the image in `ℝ` of a product `x q`, with `x` in a field with an
algebra map to `ℝ` and `q` a nonnegative rational number, is `|x| q`. -/
private theorem abs_algebraMap_mul_ratCast {R : Type} [Field R] [Algebra R ℝ] (x : R) {q : ℚ}
    (hq : 0 ≤ q) : |algebraMap R ℝ (x * (q : R))| = |algebraMap R ℝ x| * (q : ℝ) := by
  rw [_root_.map_mul, abs_mul, map_ratCast,
    abs_of_nonneg ((Rat.cast_nonneg (K := ℝ)).mpr hq)]

/-- The absolute value of the image in `ℝ` of a product `x ((2 n + 1) q)`, with `x` in a field
with an algebra map to `ℝ`, `n` a natural number and `q` a nonnegative rational number, is
`|x| (2 n + 1) q`. -/
private theorem abs_algebraMap_mul_odd_mul_ratCast {R : Type} [Field R] [Algebra R ℝ] (x : R)
    (n : ℕ) {q : ℚ} (hq : 0 ≤ q) :
    |algebraMap R ℝ (x * ((2 * (n : R) + 1) * (q : R)))| =
      |algebraMap R ℝ x| * ((2 * (n : ℝ) + 1) * (q : ℝ)) := by
  have h1 : algebraMap R ℝ ((2 * (n : R) + 1) * (q : R)) = (2 * (n : ℝ) + 1) * (q : ℝ) := by
    rw [_root_.map_mul, _root_.map_add, _root_.map_mul, map_ofNat, map_natCast, _root_.map_one,
      map_ratCast]
  rw [_root_.map_mul, abs_mul, h1, abs_of_nonneg (mul_nonneg
    (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ) + 1) ((Rat.cast_nonneg (K := ℝ)).mpr hq))]

/-! ### The four base tables under a chain of derivatives and quotients -/

/-- **The radial table of the later columns under a chain of derivatives and quotients.** For a
frequency operator `Φ` of type `(a, b)` and every array `x` over a field with an algebra map to
`ℝ`, the norm of `Φ (radialTable x)` is at most `∑_m ∑_l |x m l| (2m+2)^a ∑_j (2j+1)^b c_{l,j}`,
with `c_{l,j}` the conversion coefficients of the odd layout. -/
theorem l1Norm_apply_radialTable_le {R : Type} [Field R] [Algebra R ℝ] {M L Nβ Nθ a b : ℕ}
    {Φ : TrigPoly2 (2 * M + 3) (2 * L) R → TrigPoly2 Nβ Nθ R} (hΦ : IsFrequencyOp a b Φ)
    (x : Fin M → Fin L → R) :
    (Φ (Eigenpair.SineTrig.radialTable x)).l1Norm ≤
      absWeightedSum x (oddFreqWeight 2 a) (oddAngularNorm L b) := by
  have hsum : absWeightedSum x (oddFreqWeight 2 a) (oddAngularNorm L b) =
      ∑ l : Fin L, ∑ m : Fin M, ∑ j : Fin L, |algebraMap R ℝ (x m l)| *
        ((oddFreqWeight 2 a m : ℝ) * ((oddFreqWeight 1 b j : ℝ) *
          ((oddConversionNumerator L l j : ℝ) / 2 ^ (4 * L)))) := by
    rw [absWeightedSum, sum_comm]
    refine sum_congr rfl fun l _ ↦ sum_congr rfl fun m _ ↦ ?_
    rw [oddAngularNorm, mul_sum, mul_sum]
  rw [Eigenpair.SineTrig.radialTable, hsum]
  refine (hΦ.l1Norm_apply_sum_le _ _).trans (sum_le_sum fun l _ ↦
    (hΦ.l1Norm_apply_sum_le _ _).trans (sum_le_sum fun m _ ↦
      (hΦ.l1Norm_apply_sum_le _ _).trans (sum_le_sum fun j _ ↦
        (hΦ.l1Norm_apply_monomial_le _ _ _ _ _).trans (le_of_eq ?_))))
  rw [abs_algebraMap_mul_ratCast (R := R) _ (angularConversion_nonneg l j),
    angularConversion_eq_numerator l j]
  simp only [oddFreqWeight]
  push_cast
  ring

/-- **The polar table of the later columns under a chain of derivatives and quotients.** For a
frequency operator `Φ` of type `(a, b)` and every array `x` over a field with an algebra map to
`ℝ`, the norm of `Φ (polarTable x)` is at most
`∑_m ∑_l |x m l| (2m+2)^a ∑_j (2j+1)^(b+1) c_{l,j}`: a coefficient of the polar table has one
more factor `2j+1` than one of the radial table. -/
theorem l1Norm_apply_polarTable_le {R : Type} [Field R] [Algebra R ℝ] {M L Nβ Nθ a b : ℕ}
    {Φ : TrigPoly2 (2 * M + 3) (2 * L) R → TrigPoly2 Nβ Nθ R} (hΦ : IsFrequencyOp a b Φ)
    (x : Fin (M + 1) → Fin L → R) :
    (Φ (Eigenpair.SineTrig.polarTable x)).l1Norm ≤
      absWeightedSum x (oddFreqWeight 2 a) (oddAngularNorm L (b + 1)) := by
  have hsum : absWeightedSum x (oddFreqWeight 2 a) (oddAngularNorm L (b + 1)) =
      ∑ l : Fin L, ∑ m : Fin (M + 1), ∑ j : Fin L, |algebraMap R ℝ (x m l)| *
        ((oddFreqWeight 2 a m : ℝ) * ((oddFreqWeight 1 (b + 1) j : ℝ) *
          ((oddConversionNumerator L l j : ℝ) / 2 ^ (4 * L)))) := by
    rw [absWeightedSum, sum_comm]
    refine sum_congr rfl fun l _ ↦ sum_congr rfl fun m _ ↦ ?_
    rw [oddAngularNorm, mul_sum, mul_sum]
  rw [Eigenpair.SineTrig.polarTable, hsum]
  refine (hΦ.l1Norm_apply_sum_le _ _).trans (sum_le_sum fun l _ ↦
    (hΦ.l1Norm_apply_sum_le _ _).trans (sum_le_sum fun m _ ↦
      (hΦ.l1Norm_apply_sum_le _ _).trans (sum_le_sum fun j _ ↦
        (hΦ.l1Norm_apply_monomial_le _ _ _ _ _).trans (le_of_eq ?_))))
  rw [abs_algebraMap_mul_odd_mul_ratCast (R := R) _ _ (angularConversion_nonneg l j),
    angularConversion_eq_numerator l j]
  simp only [oddFreqWeight]
  push_cast
  ring

/-- **The swirl table under a chain of derivatives and quotients.** For a frequency operator `Φ`
of type `(a, b)` and every array `x` over a field with an algebra map to `ℝ`, the norm of
`Φ (swirlTable x)` is at most `∑_m ∑_l |x m l| (2m+2)^a (2l+2)^b`. -/
theorem l1Norm_apply_swirlTable_le {R : Type} [Field R] [Algebra R ℝ] {M L Nβ Nθ a b : ℕ}
    {Φ : TrigPoly2 (2 * M + 3) (2 * L) R → TrigPoly2 Nβ Nθ R} (hΦ : IsFrequencyOp a b Φ)
    (x : Fin M → Fin L → R) :
    (Φ (Eigenpair.SineTrig.swirlTable x)).l1Norm ≤
      absWeightedSum x (oddFreqWeight 2 a) fun l ↦ (oddFreqWeight 2 b l : ℝ) := by
  rw [Eigenpair.SineTrig.swirlTable, absWeightedSum]
  refine (hΦ.l1Norm_apply_sum_le _ _).trans (sum_le_sum fun m _ ↦
    (hΦ.l1Norm_apply_sum_le _ _).trans (sum_le_sum fun l _ ↦
      (hΦ.l1Norm_apply_monomial_le _ _ _ _ _).trans (le_of_eq ?_)))
  simp only [oddFreqWeight]
  push_cast
  ring

/-- **The pressure table under a chain of derivatives and quotients.** For a frequency operator
`Φ` of type `(a, b)` and every array `x` over a field with an algebra map to `ℝ`, the norm of
`Φ (pressureTable x)` is at most `∑_m ∑_l |x m l| (2m+2)^a (2l+1)^b`. -/
theorem l1Norm_apply_pressureTable_le {R : Type} [Field R] [Algebra R ℝ] {M L Nβ Nθ a b : ℕ}
    {Φ : TrigPoly2 (2 * M + 3) (2 * L) R → TrigPoly2 Nβ Nθ R} (hΦ : IsFrequencyOp a b Φ)
    (x : Fin M → Fin L → R) :
    (Φ (FiniteRank.OddTrig.pressureTable x)).l1Norm ≤
      absWeightedSum x (oddFreqWeight 2 a) fun l ↦ (oddFreqWeight 1 b l : ℝ) := by
  rw [FiniteRank.OddTrig.pressureTable, absWeightedSum]
  refine (hΦ.l1Norm_apply_sum_le _ _).trans (sum_le_sum fun m _ ↦
    (hΦ.l1Norm_apply_sum_le _ _).trans (sum_le_sum fun l _ ↦
      (hΦ.l1Norm_apply_monomial_le _ _ _ _ _).trans (le_of_eq ?_)))
  simp only [oddFreqWeight]
  push_cast
  ring

/-! ### The 29 factor tables -/

/-- The four coefficient arrays of a stored odd field that the factor tables read. -/
inductive OddArray
  /-- The radial coefficients of the columns `l ≥ 1`. -/
  | radial
  /-- The overwritten polar coefficients of the columns `l ≥ 1`. -/
  | polar
  /-- The swirl coefficients. -/
  | swirl
  /-- The pressure coefficients. -/
  | pressure

/-- The shape of the factor table `t < 29` of the stored odd field: the array that it reads, the
number `a` of its derivatives and quotients in `β` and the number `b` of those in `θ`. The
factors are in the order of the node formula: `0` to `7` radial, `8` to `14` polar, `15` to `22`
swirl, `23` to `25` the three quotients by `cos β`, `26` to `28` pressure. -/
def eigenNormShape (t : ℕ) : OddArray × ℕ × ℕ :=
  match t with
  | 0 => (.radial, 0, 0)
  | 1 => (.radial, 1, 0)
  | 2 => (.radial, 2, 0)
  | 3 => (.radial, 0, 1)
  | 4 => (.radial, 1, 0)
  | 5 => (.radial, 1, 1)
  | 6 => (.radial, 1, 2)
  | 7 => (.radial, 1, 3)
  | 8 => (.polar, 0, 0)
  | 9 => (.polar, 1, 0)
  | 10 => (.polar, 2, 0)
  | 11 => (.polar, 0, 1)
  | 12 => (.polar, 1, 1)
  | 13 => (.polar, 1, 2)
  | 14 => (.polar, 1, 3)
  | 15 => (.swirl, 0, 0)
  | 16 => (.swirl, 1, 0)
  | 17 => (.swirl, 2, 0)
  | 18 => (.swirl, 0, 1)
  | 19 => (.swirl, 0, 1)
  | 20 => (.swirl, 1, 1)
  | 21 => (.swirl, 1, 2)
  | 22 => (.swirl, 1, 3)
  | 23 => (.radial, 1, 0)
  | 24 => (.polar, 1, 0)
  | 25 => (.swirl, 1, 0)
  | 26 => (.pressure, 0, 0)
  | 27 => (.pressure, 1, 0)
  | 28 => (.pressure, 0, 1)
  | _ => (.radial, 0, 0)

/-- The bound of the norm of a factor table of the shape `(k, a, b)`, for the radial array `r`,
the polar array `p`, the swirl array `s` and the pressure array `q`: the weighted sum of the
absolute values of the array `k` with the weight `(2m+2)^a` in `m` and, in `l`, the weight
`∑_j (2j+1)^b c_{l,j}` (radial), `∑_j (2j+1)^(b+1) c_{l,j}` (polar), `(2l+2)^b` (swirl) or
`(2l+1)^b` (pressure). -/
noncomputable def oddNormSum {M L : ℕ} (r : Fin M → Fin L → ℚ) (p : Fin (M + 1) → Fin L → ℚ)
    (s q : Fin M → Fin L → ℚ) (k : OddArray) (a b : ℕ) : ℝ :=
  match k with
  | .radial => absWeightedSum r (oddFreqWeight 2 a) (oddAngularNorm L b)
  | .polar => absWeightedSum p (oddFreqWeight 2 a) (oddAngularNorm L (b + 1))
  | .swirl => absWeightedSum s (oddFreqWeight 2 a) fun l ↦ (oddFreqWeight 2 b l : ℝ)
  | .pressure => absWeightedSum q (oddFreqWeight 2 a) fun l ↦ (oddFreqWeight 1 b l : ℝ)

/-- The `ℓ¹` norm of the factor table `t < 29` of the stored odd layout, for the radial array
`r`, the polar array `p`, the swirl array `s` and the pressure array `q`, in the order of the
node formula. For each literal `t` it is the norm in the hypotheses `hν` and `hΔ` of
`OddTables.Sound.abs_eigenExactVars_sub_eigenProgramVars_t`. It is `0` for `t ≥ 29`. -/
noncomputable def eigenTableNorm {M L : ℕ} (r : Fin M → Fin L → ℚ)
    (p : Fin (M + 1) → Fin L → ℚ) (s q : Fin M → Fin L → ℚ) (t : ℕ) : ℝ :=
  match t with
  | 0 => TrigPoly2.l1Norm (Eigenpair.SineTrig.radialTable r)
  | 1 => TrigPoly2.l1Norm ((Eigenpair.SineTrig.radialTable r).dβ)
  | 2 => TrigPoly2.l1Norm (((Eigenpair.SineTrig.radialTable r).dβ).dβ)
  | 3 => TrigPoly2.l1Norm ((Eigenpair.SineTrig.radialTable r).dθ)
  | 4 => TrigPoly2.l1Norm (divSinβ (Eigenpair.SineTrig.radialTable r))
  | 5 => TrigPoly2.l1Norm ((divSinβ (Eigenpair.SineTrig.radialTable r)).dθ)
  | 6 => TrigPoly2.l1Norm (divSinθ ((divSinβ (Eigenpair.SineTrig.radialTable r)).dθ))
  | 7 => TrigPoly2.l1Norm ((divSinθ ((divSinβ (Eigenpair.SineTrig.radialTable r)).dθ)).dθ)
  | 8 => TrigPoly2.l1Norm (Eigenpair.SineTrig.polarTable p)
  | 9 => TrigPoly2.l1Norm ((Eigenpair.SineTrig.polarTable p).dβ)
  | 10 => TrigPoly2.l1Norm (((Eigenpair.SineTrig.polarTable p).dβ).dβ)
  | 11 => TrigPoly2.l1Norm ((Eigenpair.SineTrig.polarTable p).dθ)
  | 12 => TrigPoly2.l1Norm (divSinθ (divSinβ (Eigenpair.SineTrig.polarTable p)))
  | 13 => TrigPoly2.l1Norm ((divSinθ (divSinβ (Eigenpair.SineTrig.polarTable p))).dθ)
  | 14 => TrigPoly2.l1Norm (((divSinθ (divSinβ (Eigenpair.SineTrig.polarTable p))).dθ).dθ)
  | 15 => TrigPoly2.l1Norm (Eigenpair.SineTrig.swirlTable s)
  | 16 => TrigPoly2.l1Norm ((Eigenpair.SineTrig.swirlTable s).dβ)
  | 17 => TrigPoly2.l1Norm (((Eigenpair.SineTrig.swirlTable s).dβ).dβ)
  | 18 => TrigPoly2.l1Norm ((Eigenpair.SineTrig.swirlTable s).dθ)
  | 19 => TrigPoly2.l1Norm (divSinθ (Eigenpair.SineTrig.swirlTable s))
  | 20 => TrigPoly2.l1Norm (divSinθ (divSinβ (Eigenpair.SineTrig.swirlTable s)))
  | 21 => TrigPoly2.l1Norm ((divSinθ (divSinβ (Eigenpair.SineTrig.swirlTable s))).dθ)
  | 22 => TrigPoly2.l1Norm (((divSinθ (divSinβ (Eigenpair.SineTrig.swirlTable s))).dθ).dθ)
  | 23 => TrigPoly2.l1Norm (divCosβ (Eigenpair.SineTrig.radialTable r))
  | 24 => TrigPoly2.l1Norm (divCosβ (Eigenpair.SineTrig.polarTable p))
  | 25 => TrigPoly2.l1Norm (divCosβ (Eigenpair.SineTrig.swirlTable s))
  | 26 => TrigPoly2.l1Norm (FiniteRank.OddTrig.pressureTable q)
  | 27 => TrigPoly2.l1Norm ((FiniteRank.OddTrig.pressureTable q).dβ)
  | 28 => TrigPoly2.l1Norm ((FiniteRank.OddTrig.pressureTable q).dθ)
  | _ => 0

/-- **The norms of the 29 factor tables of the stored odd layout.** For every `M` and `L`, all
rational arrays `r`, `p`, `s`, `q` and every `t < 29`, the norm of the factor table `t` is at
most the bound `oddNormSum` of its shape `eigenNormShape t`. Each case is the statement for its
base table at the chain of maps of the factor. -/
theorem eigenTableNorm_le_oddNormSum {M L : ℕ} (r : Fin M → Fin L → ℚ)
    (p : Fin (M + 1) → Fin L → ℚ) (s q : Fin M → Fin L → ℚ) {t : ℕ} (ht : t < 29) :
    eigenTableNorm r p s q t ≤
      oddNormSum r p s q (eigenNormShape t).1 (eigenNormShape t).2.1 (eigenNormShape t).2.2 := by
  interval_cases t
  · exact l1Norm_apply_radialTable_le isFrequencyOp_id r
  · exact l1Norm_apply_radialTable_le isFrequencyOp_id.dβ r
  · exact l1Norm_apply_radialTable_le isFrequencyOp_id.dβ.dβ r
  · exact l1Norm_apply_radialTable_le isFrequencyOp_id.dθ r
  · exact l1Norm_apply_radialTable_le isFrequencyOp_id.divSinβ r
  · exact l1Norm_apply_radialTable_le isFrequencyOp_id.divSinβ.dθ r
  · exact l1Norm_apply_radialTable_le isFrequencyOp_id.divSinβ.dθ.divSinθ r
  · exact l1Norm_apply_radialTable_le isFrequencyOp_id.divSinβ.dθ.divSinθ.dθ r
  · exact l1Norm_apply_polarTable_le isFrequencyOp_id p
  · exact l1Norm_apply_polarTable_le isFrequencyOp_id.dβ p
  · exact l1Norm_apply_polarTable_le isFrequencyOp_id.dβ.dβ p
  · exact l1Norm_apply_polarTable_le isFrequencyOp_id.dθ p
  · exact l1Norm_apply_polarTable_le isFrequencyOp_id.divSinβ.divSinθ p
  · exact l1Norm_apply_polarTable_le isFrequencyOp_id.divSinβ.divSinθ.dθ p
  · exact l1Norm_apply_polarTable_le isFrequencyOp_id.divSinβ.divSinθ.dθ.dθ p
  · exact l1Norm_apply_swirlTable_le isFrequencyOp_id s
  · exact l1Norm_apply_swirlTable_le isFrequencyOp_id.dβ s
  · exact l1Norm_apply_swirlTable_le isFrequencyOp_id.dβ.dβ s
  · exact l1Norm_apply_swirlTable_le isFrequencyOp_id.dθ s
  · exact l1Norm_apply_swirlTable_le isFrequencyOp_id.divSinθ s
  · exact l1Norm_apply_swirlTable_le isFrequencyOp_id.divSinβ.divSinθ s
  · exact l1Norm_apply_swirlTable_le isFrequencyOp_id.divSinβ.divSinθ.dθ s
  · exact l1Norm_apply_swirlTable_le isFrequencyOp_id.divSinβ.divSinθ.dθ.dθ s
  · exact l1Norm_apply_radialTable_le isFrequencyOp_id.divCosβ r
  · exact l1Norm_apply_polarTable_le isFrequencyOp_id.divCosβ p
  · exact l1Norm_apply_swirlTable_le isFrequencyOp_id.divCosβ s
  · exact l1Norm_apply_pressureTable_le isFrequencyOp_id q
  · exact l1Norm_apply_pressureTable_le isFrequencyOp_id.dβ q
  · exact l1Norm_apply_pressureTable_le isFrequencyOp_id.dθ q

end NavierStokes.Nonuniqueness.Exact.EigenResidual
