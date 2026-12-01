/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Transport.OddLaurent
public import NavierStokes.Nonuniqueness.Exact.Transport.TableValues
public import NavierStokes.Nonuniqueness.Exact.Odd.SineTables
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# The later columns of an odd field from the cosine parts of a row program

## Motivation

The row program of the forcing fields of (4.57) of arXiv:2509.25116v3 (p. 40) knows the columns
`l ≥ 1` and the swirl of the eigenfunction at a row `β_a` through the cosine parts of level 8's
two stages, run on rounded data rows with the coefficient rows of the odd class. How far are
the ten transported values of the tables of these columns from the cosine series of the parts,
at every `θ`?

## The idea

Each of the ten tables is separable: a sum over the columns of a sum over the radial modes
(coefficient times a sine in `β`) times an angular part, which is `sin^σ θ` times a cosine
series of one of the six kinds of the odd class (`Exact/Transport/OddLaurent.lean`). For a
table whose array is the stored data, level 8's `abs_factor_sub_laurent_le` bounds the distance
to the series of the rounded rows: the error of the stored words of `β`, the rounding of the
coefficient rows and the two floors of the program. The stored rows of the eigenfunction are
rounded, so the array of the field is only within `εd` of the stored one; a table is linear in
its array, so the two tables differ by at most `εd` times the sum of the weights of the modes
in `β` times the number of columns times the bound of the angular part.

## Main results

* `oddAngularPart`, `approxEval_oddRadial` and its nine companions (all real arrays, all modes):
  the ten tables in separable form.
* `oddAngularPart_zero_eq_laurent` to `oddAngularPart_six_eq_laurent` (all `L`, all columns,
  every `θ`): the seven angular parts as cosine series.
* `abs_sepTable_sub_le` (all separable tables): the change of a value with the array.
* `LaurentKernel.abs_factor_sub_cosPart_le_of_rows` (all valid programs, all separable tables,
  all coefficient rows within `1/2` of scaled Laurent coefficients): one factor of one field
  from the cosine part. Level 8's `abs_factor_sub_cosPart_le` is the even class (an `example`).
* `LaurentKernel.abs_oddFactor_sub_cosPart_le` (all valid programs with the rows of the odd
  class): the same for an array within `εd` of the stored data.
* `LaurentKernel.LaterData`, `oddPartError`,
  `LaurentKernel.abs_laterTransportedValue_sub_cosPart_le` (all valid programs with the rows of
  the odd class, all odd fields within `εd` of the data, all nodes, every `θ`): the ten
  transported values of `B.laterVelocityTrig` against the cosine parts.
* `LaurentKernel.abs_stageOneVal_le_of_guard` (all valid programs): the bound of the first
  stages that the theorem asks for, from the guards of the stages.

## Relations

The twin for the even class is `Profile/FiniteRank/Laurent/Bridge.lean`
(`abs_factor_sub_cosPart_le`, `partError`, `abs_transportedValue_sub_cosPart_le`), whose proofs
are followed line by line; `sinFactor`, `cast_stageOneVal`, `cosPartVal_eq`, `groupKind`,
`abs_factor_sub_laurent_le` and `FiniteRank.abs_sinPart_sub_le` with its companions are used as
they are. The tables are `Eigenpair.SineTrig.radialTable`, `polarTable`, `swirlTable` and
`Eigenpair.CandidateCoefficients.laterVelocityTrig` (`Exact/Odd/SineTables.lean`); the ten
values are `tableTransportedValues` (`Exact/Transport/TableValues.lean`). The rational twins of
the three base forms are `Exact.EigenResidual.approxEval_sineRadialTable` and its companions
(`ExactCert/EigenResidual/FactorModes.lean`, another grouping of the sum, rational arrays).
The instance for the November data is `Exact/Transport/NovemberOddBridge.lean`.

## What stays open

The bounds `Tang` of the angular parts and the distance `εd` of the field from the data are
hypotheses here; the bounds are `abs_oddAngularPart_le` with `oddTang`
(`Exact/Transport/OddErrorBounds.lean`). The first column of an odd field is not in these
tables: its bridge is `Exact/Transport/FirstBridge.lean`.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank.Laurent

open PDE.Analysis PDE.Analysis.TrigPoly2 CAS.Numerics Finset
open NavierStokes.SpectralProfile.Eigenpair (angularConversion scalarAngularBasis
  polarAngularBasis)
open NavierStokes.SpectralProfile.Eigenpair.SineTrig (radialTable polarTable swirlTable)

/-! ### The angular parts of the odd class -/

/-- The angular part of kind `0, …, 6` of the column `l` of an odd field as a function of the
modes in `θ`: `0` radial, `1` its `θ`-derivative, `2` polar, `3` its `θ`-derivative, `4` swirl,
`5` its `θ`-derivative, `6` the swirl over `sin θ`. The kinds are those of level 8's
`angularPart`. -/
def oddAngularPart (L kind : ℕ) (Θ : Fin 2 → ℕ → ℝ) (l : Fin L) : ℝ :=
  match kind with
  | 0 => ∑ j : Fin L, (angularConversion L l j : ℝ) * Θ 0 (2 * j + 1)
  | 1 => ∑ j : Fin L, (angularConversion L l j : ℝ) * (derivModes Θ) 0 (2 * j + 1)
  | 2 => ∑ j : Fin L, (angularConversion L l j : ℝ) * ((2 * (j : ℝ) + 1) * Θ 1 (2 * j + 1))
  | 3 => ∑ j : Fin L, (angularConversion L l j : ℝ) *
      ((2 * (j : ℝ) + 1) * (derivModes Θ) 1 (2 * j + 1))
  | 4 => Θ 1 (2 * l + 2)
  | 5 => (derivModes Θ) 1 (2 * l + 2)
  | _ => (divSinModes Θ) 1 (2 * l + 2)

/-- The sine part of the differentiated modes is the part of the derivative of the sines. -/
theorem sinPart_derivModes (A : Fin 2 → ℕ → ℝ) (m : ℕ) :
    sinPart (derivModes A) m = dsinPart A m := by
  simp only [sinPart, dsinPart, derivModes_one, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]

variable {M L : ℕ}

/-- The radial table of a real array with replaced modes, in separable form. -/
theorem approxEval_oddRadial (a : Fin M → Fin L → ℝ) (A Θ : Fin 2 → ℕ → ℝ) :
    (radialTable a).approxEval A Θ =
      ∑ l : Fin L, (∑ m : Fin M, a m l * sinPart A m) * oddAngularPart L 0 Θ l := by
  simp only [radialTable, approxEval_sum, approxEval_monomial, Algebra.algebraMap_self,
    RingHom.id_apply, oddAngularPart, sinPart]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [sum_mul_sum]
  refine sum_congr rfl fun m _ ↦ sum_congr rfl fun j _ ↦ ?_
  ring

/-- The `β`-derivative of the radial table with replaced modes, in separable form. -/
theorem approxEval_dβ_oddRadial (a : Fin M → Fin L → ℝ) (A Θ : Fin 2 → ℕ → ℝ) :
    (radialTable a).dβ.approxEval A Θ =
      ∑ l : Fin L, (∑ m : Fin M, a m l * dsinPart A m) * oddAngularPart L 0 Θ l := by
  rw [approxEval_dβ, approxEval_oddRadial]
  simp only [sinPart_derivModes]

/-- The `θ`-derivative of the radial table with replaced modes, in separable form. -/
theorem approxEval_dθ_oddRadial (a : Fin M → Fin L → ℝ) (A Θ : Fin 2 → ℕ → ℝ) :
    (radialTable a).dθ.approxEval A Θ =
      ∑ l : Fin L, (∑ m : Fin M, a m l * sinPart A m) * oddAngularPart L 1 Θ l := by
  rw [approxEval_dθ, approxEval_oddRadial]
  rfl

/-- The polar table of a real array with replaced modes, in separable form. -/
theorem approxEval_oddPolar (a : Fin (M + 1) → Fin L → ℝ) (A Θ : Fin 2 → ℕ → ℝ) :
    (polarTable a).approxEval A Θ =
      ∑ l : Fin L, (∑ m : Fin (M + 1), a m l * sinPart A m) * oddAngularPart L 2 Θ l := by
  simp only [polarTable, approxEval_sum, approxEval_monomial, Algebra.algebraMap_self,
    RingHom.id_apply, oddAngularPart, sinPart]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [sum_mul_sum]
  refine sum_congr rfl fun m _ ↦ sum_congr rfl fun j _ ↦ ?_
  ring

/-- The `β`-derivative of the polar table with replaced modes, in separable form. -/
theorem approxEval_dβ_oddPolar (a : Fin (M + 1) → Fin L → ℝ) (A Θ : Fin 2 → ℕ → ℝ) :
    (polarTable a).dβ.approxEval A Θ =
      ∑ l : Fin L, (∑ m : Fin (M + 1), a m l * dsinPart A m) * oddAngularPart L 2 Θ l := by
  rw [approxEval_dβ, approxEval_oddPolar]
  simp only [sinPart_derivModes]

/-- The `θ`-derivative of the polar table with replaced modes, in separable form. -/
theorem approxEval_dθ_oddPolar (a : Fin (M + 1) → Fin L → ℝ) (A Θ : Fin 2 → ℕ → ℝ) :
    (polarTable a).dθ.approxEval A Θ =
      ∑ l : Fin L, (∑ m : Fin (M + 1), a m l * sinPart A m) * oddAngularPart L 3 Θ l := by
  rw [approxEval_dθ, approxEval_oddPolar]
  rfl

/-- The swirl table of a real array with replaced modes, in separable form. -/
theorem approxEval_oddSwirl (a : Fin M → Fin L → ℝ) (A Θ : Fin 2 → ℕ → ℝ) :
    (swirlTable a).approxEval A Θ =
      ∑ l : Fin L, (∑ m : Fin M, a m l * sinPart A m) * oddAngularPart L 4 Θ l := by
  simp only [swirlTable, approxEval_sum, approxEval_monomial, Algebra.algebraMap_self,
    RingHom.id_apply, oddAngularPart, sinPart, sum_mul]
  rw [sum_comm]

/-- The `β`-derivative of the swirl table with replaced modes, in separable form. -/
theorem approxEval_dβ_oddSwirl (a : Fin M → Fin L → ℝ) (A Θ : Fin 2 → ℕ → ℝ) :
    (swirlTable a).dβ.approxEval A Θ =
      ∑ l : Fin L, (∑ m : Fin M, a m l * dsinPart A m) * oddAngularPart L 4 Θ l := by
  rw [approxEval_dβ, approxEval_oddSwirl]
  simp only [sinPart_derivModes]

/-- The `θ`-derivative of the swirl table with replaced modes, in separable form. -/
theorem approxEval_dθ_oddSwirl (a : Fin M → Fin L → ℝ) (A Θ : Fin 2 → ℕ → ℝ) :
    (swirlTable a).dθ.approxEval A Θ =
      ∑ l : Fin L, (∑ m : Fin M, a m l * sinPart A m) * oddAngularPart L 5 Θ l := by
  rw [approxEval_dθ, approxEval_oddSwirl]
  rfl

/-- The swirl table over `sin θ` with replaced modes, in separable form. -/
theorem approxEval_divSinθ_oddSwirl (a : Fin M → Fin L → ℝ) (A Θ : Fin 2 → ℕ → ℝ) :
    (divSinθ (swirlTable a)).approxEval A Θ =
      ∑ l : Fin L, (∑ m : Fin M, a m l * sinPart A m) * oddAngularPart L 6 Θ l := by
  rw [approxEval_divSinθ, approxEval_oddSwirl]
  rfl

/-! ### The angular parts as cosine series -/

section Angular

variable (l : Fin L) (θ : ℝ)

/-- The radial part at the exact modes is the Laurent series of the kind `0`. -/
theorem oddAngularPart_zero_eq_laurent :
    oddAngularPart L 0 (trigModes θ) l =
      laurentCos (2 * L) (oddLaurentExact L (2 * L) 0 l) θ := by
  rw [← scalarAngularBasis_eq_laurent]
  unfold scalarAngularBasis
  change ∑ j : Fin L, (angularConversion L l j : ℝ) *
    Real.cos (((2 * (j : ℕ) + 1 : ℕ) : ℝ) * θ) = _
  refine sum_congr rfl fun j _ ↦ ?_
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]

/-- The `θ`-derivative of the radial part at the exact modes is `sin θ` times the Laurent series
of the kind `1`. -/
theorem oddAngularPart_one_eq_laurent :
    oddAngularPart L 1 (trigModes θ) l =
      Real.sin θ * laurentCos (2 * L) (oddLaurentExact L (2 * L) 1 l) θ := by
  rw [← neg_polarAngularBasis_eq_laurent]
  unfold polarAngularBasis
  rw [← sum_neg_distrib]
  change ∑ j : Fin L, (angularConversion L l j : ℝ) * (-(((2 * (j : ℕ) + 1 : ℕ) : ℝ)) *
    Real.sin (((2 * (j : ℕ) + 1 : ℕ) : ℝ) * θ)) = _
  refine sum_congr rfl fun j _ ↦ ?_
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  ring

/-- The polar part at the exact modes is `sin θ` times the Laurent series of the kind `2`. -/
theorem oddAngularPart_two_eq_laurent :
    oddAngularPart L 2 (trigModes θ) l =
      Real.sin θ * laurentCos (2 * L) (oddLaurentExact L (2 * L) 2 l) θ := by
  rw [← polarAngularBasis_eq_laurent]
  unfold polarAngularBasis
  change ∑ j : Fin L, (angularConversion L l j : ℝ) * ((2 * (j : ℝ) + 1) *
    Real.sin (((2 * (j : ℕ) + 1 : ℕ) : ℝ) * θ)) = _
  refine sum_congr rfl fun j _ ↦ ?_
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  ring

/-- The `θ`-derivative of the polar part at the exact modes is the Laurent series of the kind
`3`. -/
theorem oddAngularPart_three_eq_laurent :
    oddAngularPart L 3 (trigModes θ) l =
      laurentCos (2 * L) (oddLaurentExact L (2 * L) 3 l) θ := by
  rw [← polarDeriv_eq_laurent]
  change ∑ j : Fin L, (angularConversion L l j : ℝ) * ((2 * (j : ℝ) + 1) *
    (((2 * (j : ℕ) + 1 : ℕ) : ℝ) * Real.cos (((2 * (j : ℕ) + 1 : ℕ) : ℝ) * θ))) = _
  refine sum_congr rfl fun j _ ↦ ?_
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  ring

/-- The swirl part at the exact modes is `sin θ` times the Laurent series of the kind `5`. -/
theorem oddAngularPart_four_eq_laurent :
    oddAngularPart L 4 (trigModes θ) l =
      Real.sin θ * laurentCos (2 * L) (oddLaurentExact L (2 * L) 5 l) θ := by
  rw [← swirl_eq_laurent]
  change Real.sin (((2 * (l : ℕ) + 2 : ℕ) : ℝ) * θ) = _
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]

/-- The `θ`-derivative of the swirl part at the exact modes is the Laurent series of the kind
`4`. -/
theorem oddAngularPart_five_eq_laurent :
    oddAngularPart L 5 (trigModes θ) l =
      laurentCos (2 * L) (oddLaurentExact L (2 * L) 4 l) θ := by
  rw [← swirlDeriv_eq_laurent]
  change ((2 * (l : ℕ) + 2 : ℕ) : ℝ) * Real.cos (((2 * (l : ℕ) + 2 : ℕ) : ℝ) * θ) = _
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]

/-- The swirl part over `sin θ` at the exact modes is the Laurent series of the kind `5`. -/
theorem oddAngularPart_six_eq_laurent :
    oddAngularPart L 6 (trigModes θ) l =
      laurentCos (2 * L) (oddLaurentExact L (2 * L) 5 l) θ :=
  swirlDivSin_eq_laurent l θ

end Angular

/-! ### The change of a separable table with its array -/

/-- **The value of a separable table changes little with its array.** If two tables have the
separable forms of the arrays `c` and `c'` with the same parts, the arrays differ by at most
`εd`, the `β` parts are bounded by `w` and the angular parts by `Tθ`, the values differ by at
most `εd (∑ₘ wₘ) L Tθ`. For all tables, parts and arrays. -/
theorem abs_sepTable_sub_le {Mβ Mθ n₁ L : ℕ} (Tb Tb' : TrigPoly2 Mβ Mθ ℝ)
    (c c' : Fin n₁ → Fin L → ℝ) (βp : (Fin 2 → ℕ → ℝ) → ℕ → ℝ)
    (θp : (Fin 2 → ℕ → ℝ) → Fin L → ℝ)
    (hF : ∀ A Θ, Tb.approxEval A Θ = ∑ l : Fin L, (∑ m : Fin n₁, c m l * βp A m) * θp Θ l)
    (hF' : ∀ A Θ, Tb'.approxEval A Θ = ∑ l : Fin L, (∑ m : Fin n₁, c' m l * βp A m) * θp Θ l)
    (β θ : ℝ) (w : ℕ → ℝ) (hβ : ∀ m : Fin n₁, |βp (trigModes β) m| ≤ w m) {Tθ εd : ℝ}
    (hε : 0 ≤ εd) (hT : ∀ l, |θp (trigModes θ) l| ≤ Tθ) (hc : ∀ m l, |c m l - c' m l| ≤ εd) :
    |Tb.eval β θ - Tb'.eval β θ| ≤ εd * (∑ m : Fin n₁, w m) * (L * Tθ) := by
  rw [Tb.eval_eq_approxEval, Tb'.eval_eq_approxEval, hF, hF', ← sum_sub_distrib]
  have hw : 0 ≤ εd * ∑ m : Fin n₁, w m :=
    mul_nonneg hε (sum_nonneg fun m _ ↦ (abs_nonneg _).trans (hβ m))
  have hterm : ∀ l : Fin L,
      |(∑ m : Fin n₁, c m l * βp (trigModes β) m) * θp (trigModes θ) l -
        (∑ m : Fin n₁, c' m l * βp (trigModes β) m) * θp (trigModes θ) l| ≤
        εd * (∑ m : Fin n₁, w m) * Tθ := by
    intro l
    rw [← sub_mul, ← sum_sub_distrib, abs_mul]
    have h1 : |∑ m : Fin n₁, (c m l * βp (trigModes β) m - c' m l * βp (trigModes β) m)| ≤
        εd * ∑ m : Fin n₁, w m := by
      rw [mul_sum]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m _ ↦ ?_)
      rw [← sub_mul, abs_mul]
      exact mul_le_mul (hc m l) (hβ m) (abs_nonneg _) hε
    exact mul_le_mul h1 (hT l) (abs_nonneg _) hw
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun l _ ↦ hterm l).trans (le_of_eq ?_))
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

namespace LaurentKernel

variable {K : LaurentKernel} {Dmax Lmax : ℕ}

/-! ### One factor of one field -/

/-- **One factor of one field, for any coefficient rows.** A separable table whose array is
the data of the field `j` over `λ_l 2^D`, and whose angular parts are `s(θ)` times the Laurent
series of rows `Lc l`, is within the error of the words, of the rounded coefficient rows and of
the two floors of `s(θ)` times the series of the cosine part `v`, when the coefficient rows of
the group of `v` are within `1/2` of `2^qΛ Lc / λ_l`. For all valid programs. -/
theorem abs_factor_sub_cosPart_le_of_rows (hK : K.Valid Dmax Lmax) (hN : 0 < K.N)
    (hlit : WordsSound K.N K.lit) {j D qΛ p : ℕ}
    (hp : p + K.r₂ + K.r₁ = 62 + D + qΛ) (a v : ℕ) {g t A n₁ : ℕ} {βk : Bool}
    (hgt : partGroup v = (g, t)) (hA : groupArray g = A) (hβ : groupBeta g = βk)
    (hn₁ : K.nrows A = n₁) {Mβ Mθ : ℕ} (Tb : TrigPoly2 Mβ Mθ ℝ)
    (c : Fin n₁ → Fin K.L → ℝ) (θp : (Fin 2 → ℕ → ℝ) → Fin K.L → ℝ)
    (hF : ∀ A' Θ, Tb.approxEval A' Θ = ∑ l : Fin K.L,
      (∑ m : Fin n₁, c m l * betaPart βk A' m) * θp Θ l)
    (lam : Fin K.L → ℝ) (hlam0 : ∀ l, 0 < lam l)
    (hc : ∀ m l, c m l = (K.dataVal A m (K.L * j + l) : ℝ) / (lam l * 2 ^ D))
    (Lc : Fin K.L → ℕ → ℝ)
    (hΛ : ∀ l : Fin K.L, ∀ i < K.q,
      |(K.lamVal g l (K.q * t + i) : ℝ) - 2 ^ qΛ * Lc l i / lam l| ≤ 1 / 2)
    (θ sθ : ℝ) (hs : |sθ| ≤ 1)
    (hθp : ∀ l : Fin K.L, θp (trigModes θ) l = sθ * laurentCos K.T (Lc l) θ)
    {Tθ : ℝ} (hTθ : ∀ l, |θp (trigModes θ) l| ≤ Tθ) {Smax : ℝ}
    (hSm : ∀ l < K.L, |(K.stageOneVal a A βk (K.L * j + l) : ℝ)| ≤ Smax) :
    |Tb.eval ((a : ℝ) * Real.pi / (2 * K.N)) θ -
        sθ * laurentCos K.T (fun i ↦ (K.cosPartVal a v j i : ℝ) / 2 ^ p) θ| ≤
      (∑ l : Fin K.L, ∑ m : Fin n₁, |c m l| * betaWeight βk m) * (1 / 2 ^ 62 * Tθ) +
        (2 * K.T + 1) * (K.L * Smax / 2 ^ (63 + D + qΛ) +
          K.L * Lmax * 2 ^ K.r₁ / 2 ^ (62 + D + qΛ) + 1 / 2 ^ p) := by
  -- Level 8's proof of `abs_factor_sub_cosPart_le`, with `hΛ` in place of its three hypotheses
  -- on the rows.
  subst hn₁
  have hq : K.q = 2 * K.T + 1 := rfl
  have hcp : (fun i ↦ (K.cosPartVal a v j i : ℝ) / 2 ^ p) = fun i ↦
      (((∑ l : Fin K.L, K.stageOneVal a A βk (K.L * j + l) / 2 ^ K.r₁ *
          K.lamVal g l (K.q * t + i)) / 2 ^ K.r₂ : ℤ) : ℝ) / 2 ^ p := by
    funext i; rw [cosPartVal_eq, hgt]; simp only [hA, hβ]
  have hgt' := partGroup_lt v
  rw [hgt] at hgt'
  rw [hcp]
  refine abs_factor_sub_laurent_le Tb c (betaPart βk) θp hF (wordModes K.N K.lit a) _ θ
    (betaWeight βk) (fun m ↦ ?_) (fun m ↦ ?_) sθ hs Lc hθp hTθ hp lam hlam0
    (fun l ↦ K.stageOneVal a A βk (K.L * j + l))
    (fun l ↦ ?_) (fun l i ↦ K.lamVal g l (K.q * t + i))
    (fun l i hi ↦ ?_) (fun l ↦ hSm l l.isLt) (fun l i hi ↦ ?_)
  · cases βk
    · simpa [betaPart, betaWeight] using abs_sinPart_trigModes_le _ m
    · simpa [betaPart, betaWeight] using abs_dsinPart_trigModes_le _ m
  · cases βk
    · simpa [betaPart, betaWeight] using abs_sinPart_sub_le hN hlit a m
    · simpa [betaPart, betaWeight] using abs_dsinPart_sub_le hN hlit a m
  · exact cast_stageOneVal a _ _ l (lam l) (hlam0 l) (fun m ↦ c m l) (fun m ↦ hc m l)
  · exact hΛ l i (by rw [hq]; exact hi)
  · have := hK.lam_bound g hgt'.1 l l.isLt (K.q * t + i) (by
      have ht := hgt'.2
      have : K.q * t + i < K.q * (t + 1) := by rw [hq] at *; nlinarith
      exact lt_of_lt_of_le this (Nat.mul_le_mul_left _ ht))
    unfold lamVal at this ⊢
    rw [← Int.cast_abs, Int.abs_eq_natAbs]
    exact_mod_cast this

/-- Level 8's `abs_factor_sub_cosPart_le` is the case of the rows of the even class. -/
example : type_of% @abs_factor_sub_cosPart_le := by
  intro K Dmax Lmax hK hN hlit j D qΛ p hp a v g t A n₁ βk hgt hA hβ hn₁ Mβ Mθ Tb c κ₀ κ hF lam
    hlam0 hc hscale hlam θ sθ hs hθp Tθ hTθ Smax hSm
  exact abs_factor_sub_cosPart_le_of_rows hK hN hlit hp a v hgt hA hβ hn₁ Tb c
    (angularPart K.L κ₀) hF lam hlam0 hc (fun l ↦ laurentExact K.L K.T κ l)
    (fun l i hi ↦ by
      rw [hlam l l.isLt i hi, ← hscale l]
      exact abs_laurentCoeffInt_sub_le _ _ _ _ _ _) θ sθ hs hθp hTθ hSm

/-- The data array `A` of the field `j` of a program on the grid `2^-D`, as a real array with
`n` rows. -/
def dataArray (K : LaurentKernel) (j D A n : ℕ) (m : Fin n) (l : Fin K.L) : ℝ :=
  (K.dataVal A m (K.L * j + l) : ℝ) / 2 ^ D

/-- **One factor of one odd field whose array is near the data.** The twin of level 8's
`abs_factor_sub_cosPart_le` for the rows of the odd class, with a table `Tb` whose array `c` is
within `εd` of the data of the field `j` (the table `Tb'` of the data has the same form). For
all valid programs. -/
theorem abs_oddFactor_sub_cosPart_le (hK : K.Valid Dmax Lmax) (hN : 0 < K.N)
    (hlit : WordsSound K.N K.lit) {j D qΛ p : ℕ}
    (hp : p + K.r₂ + K.r₁ = 62 + D + qΛ) (a v : ℕ) {g t A n₁ : ℕ} {βk : Bool}
    (hgt : partGroup v = (g, t)) (hA : groupArray g = A) (hβ : groupBeta g = βk)
    (hn₁ : K.nrows A = n₁) {Mβ Mθ : ℕ} (Tb Tb' : TrigPoly2 Mβ Mθ ℝ)
    (c : Fin n₁ → Fin K.L → ℝ) (κ₀ κ : ℕ)
    (hF : ∀ A' Θ, Tb.approxEval A' Θ = ∑ l : Fin K.L,
      (∑ m : Fin n₁, c m l * betaPart βk A' m) * oddAngularPart K.L κ₀ Θ l)
    (hF' : ∀ A' Θ, Tb'.approxEval A' Θ = ∑ l : Fin K.L,
      (∑ m : Fin n₁, K.dataArray j D A n₁ m l * betaPart βk A' m) *
        oddAngularPart K.L κ₀ Θ l)
    {εd : ℝ} (hε : 0 ≤ εd) (hc : ∀ m l, |c m l - K.dataArray j D A n₁ m l| ≤ εd)
    (hlam : ∀ l < K.L, ∀ i < K.q, K.lamVal g l (K.q * t + i) =
      oddLaurentCoeffInt K.L K.T qΛ κ l i)
    (θ sθ : ℝ) (hs : |sθ| ≤ 1)
    (hθp : ∀ l : Fin K.L, oddAngularPart K.L κ₀ (trigModes θ) l =
      sθ * laurentCos K.T (oddLaurentExact K.L K.T κ l) θ)
    {Tθ : ℝ} (hTθ : ∀ l, |oddAngularPart K.L κ₀ (trigModes θ) l| ≤ Tθ) {Smax : ℝ}
    (hSm : ∀ l < K.L, |(K.stageOneVal a A βk (K.L * j + l) : ℝ)| ≤ Smax) :
    |Tb.eval ((a : ℝ) * Real.pi / (2 * K.N)) θ -
        sθ * laurentCos K.T (fun i ↦ (K.cosPartVal a v j i : ℝ) / 2 ^ p) θ| ≤
      εd * (∑ m : Fin n₁, betaWeight βk m) * (K.L * Tθ) +
        ((∑ l : Fin K.L, ∑ m : Fin n₁, |K.dataArray j D A n₁ m l| * betaWeight βk m) *
            (1 / 2 ^ 62 * Tθ) +
          (2 * K.T + 1) * (K.L * Smax / 2 ^ (63 + D + qΛ) +
            K.L * Lmax * 2 ^ K.r₁ / 2 ^ (62 + D + qΛ) + 1 / 2 ^ p)) := by
  have hβ1 : ∀ m : Fin n₁,
      |betaPart βk (trigModes ((a : ℝ) * Real.pi / (2 * K.N))) m| ≤ betaWeight βk m := by
    intro m
    cases βk
    · simpa [betaPart, betaWeight] using abs_sinPart_trigModes_le _ m
    · simpa [betaPart, betaWeight] using abs_dsinPart_trigModes_le _ m
  have h1 := abs_sepTable_sub_le Tb Tb' c (K.dataArray j D A n₁) (betaPart βk)
    (oddAngularPart K.L κ₀) hF hF' ((a : ℝ) * Real.pi / (2 * K.N)) θ (betaWeight βk) hβ1 hε
    hTθ hc
  have h2 := abs_factor_sub_cosPart_le_of_rows hK hN hlit hp a v hgt hA hβ hn₁ Tb'
    (K.dataArray j D A n₁) (oddAngularPart K.L κ₀) hF' (fun _ ↦ (1 : ℝ)) (fun _ ↦ one_pos)
    (fun m l ↦ by simp [dataArray]) (fun l ↦ oddLaurentExact K.L K.T κ l)
    (fun l i hi ↦ by
      have h := abs_oddLaurentCoeffInt_sub_le K.L K.T qΛ κ l i
      rw [← hlam l l.isLt i hi] at h
      simpa using h)
    θ sθ hs hθp hTθ hSm
  calc _ ≤ |Tb.eval ((a : ℝ) * Real.pi / (2 * K.N)) θ -
          Tb'.eval ((a : ℝ) * Real.pi / (2 * K.N)) θ| +
        |Tb'.eval ((a : ℝ) * Real.pi / (2 * K.N)) θ -
          sθ * laurentCos K.T (fun i ↦ (K.cosPartVal a v j i : ℝ) / 2 ^ p) θ| :=
        abs_sub_le _ _ _
    _ ≤ _ := add_le_add h1 h2

/-! ### The ten transported values of the later columns -/

/-- The arrays of the columns `l ≥ 1` and of the swirl of the odd field `B` are within `εd` of
the data of the field `j` of the program on the grid `2^-D`. The stored rows of an odd field
are rounded, so there is no equality as in level 8's `FieldData`. -/
structure LaterData (K : LaurentKernel)
    (B : SpectralProfile.Eigenpair.CandidateCoefficients K.M K.L) (j D : ℕ) (εd : ℝ) :
    Prop where
  /-- The distance is not negative. -/
  nonneg : 0 ≤ εd
  /-- The radial array without its first column is within `εd` of the data array `0`. -/
  rad : ∀ (m : Fin K.M) (l : Fin K.L), |B.laterRadial m l - K.dataArray j D 0 K.M m l| ≤ εd
  /-- The overwritten polar array without its first column is within `εd` of the data array
  `1`. -/
  pol : ∀ (m : Fin (K.M + 1)) (l : Fin K.L),
    |B.laterPolar m l - K.dataArray j D 1 (K.M + 1) m l| ≤ εd
  /-- The swirl array is within `εd` of the data array `2`. -/
  sw : ∀ (m : Fin K.M) (l : Fin K.L), |B.swirl m l - K.dataArray j D 2 K.M m l| ≤ εd

/-- The weighted sum of the absolute values of the data array `arr` of the field `j` on the
grid `2^-D`, with the weights of the `β` kind `βk`: the twin of level 8's `fieldCoeffSum` for
the stored data. -/
def dataCoeffSum (K : LaurentKernel) (j D arr : ℕ) (βk : Bool) : ℝ :=
  cond (Nat.beq arr 1)
    (∑ l : Fin K.L, ∑ m : Fin (K.M + 1), |K.dataArray j D 1 (K.M + 1) m l| * betaWeight βk m)
    (∑ l : Fin K.L, ∑ m : Fin K.M, |K.dataArray j D arr K.M m l| * betaWeight βk m)

/-- The sum of the weights of the `β` parts of the rows of the array `arr` of a program with
`M` radial modes: `M + 1` rows for the polar array `1`. -/
def betaWeightSum (M arr : ℕ) (βk : Bool) : ℝ :=
  cond (Nat.beq arr 1) (∑ m : Fin (M + 1), betaWeight βk m) (∑ m : Fin M, betaWeight βk m)

/-- The error of the transported value `v` of the later columns of an odd field from the cosine
parts of the field `j` of a program: the distance `εd` of the field from the data, the errors
of the stored words against the data, and the roundings of the program. `Tang κ` bounds the
angular part of kind `κ`. -/
def oddPartError (K : LaurentKernel) (Tang : ℕ → ℝ) (j D qΛ p Lmax : ℕ) (Smax εd : ℝ)
    (v : ℕ) : ℝ :=
  εd * betaWeightSum K.M (factorArray v) (factorBeta v) * (K.L * Tang (factorAngular v)) +
    (K.dataCoeffSum j D (factorArray v) (factorBeta v) *
        (1 / 2 ^ 62 * Tang (factorAngular v)) +
      (2 * K.T + 1) * (K.L * Smax / 2 ^ (63 + D + qΛ) +
        K.L * Lmax * 2 ^ K.r₁ / 2 ^ (62 + D + qΛ) + 1 / 2 ^ p))

/-- **The transported values of the later columns of an odd field from the cosine parts of the
program.** For a valid program with the coefficient rows of the odd class on the window
`T = 2L`, an odd field `B` whose later columns and swirl are within `εd` of the data of the
field `j`, every node `a` and every `θ`: each of the ten transported values of the tables
`B.laterVelocityTrig` at `β = a π / (2N)` is within `oddPartError` of `sin^σ θ` times the
cosine series of the part `v` on the grid `2^-p`. -/
theorem abs_laterTransportedValue_sub_cosPart_le (hK : K.Valid Dmax Lmax) (hT : K.T = 2 * K.L)
    (hN : 0 < K.N) (hlit : WordsSound K.N K.lit)
    {B : SpectralProfile.Eigenpair.CandidateCoefficients K.M K.L} {j D : ℕ} {εd : ℝ}
    (hB : K.LaterData B j D εd) {qΛ p : ℕ} (hlam : K.OddLamRows qΛ)
    (hp : p + K.r₂ + K.r₁ = 62 + D + qΛ) (a : ℕ) {Smax : ℝ}
    (hSm : ∀ g < 6, ∀ l < K.L,
      |(K.stageOneVal a (groupArray g) (groupBeta g) (K.L * j + l) : ℝ)| ≤ Smax)
    {Tang : ℕ → ℝ} (hTa : ∀ κ < 7, ∀ (l : Fin K.L) (θ : ℝ),
      |oddAngularPart K.L κ (trigModes θ) l| ≤ Tang κ) (v : Fin 10) (θ : ℝ) :
    |tableTransportedValues B.laterVelocityTrig ((a : ℝ) * Real.pi / (2 * K.N)) θ v -
        sinFactor v θ * laurentCos K.T (fun i ↦ (K.cosPartVal a v j i : ℝ) / 2 ^ p) θ| ≤
      oddPartError K Tang j D qΛ p Lmax Smax εd v := by
  have hW : K.T = 2 * K.L := hT
  unfold oddPartError
  -- Level 8's proof of `abs_transportedValue_sub_cosPart_le`, case by case.
  fin_cases v
  · have := abs_oddFactor_sub_cosPart_le hK hN hlit hp a 0 (g := 0) (t := 0) (A := 0)
      (βk := false) rfl rfl rfl (by simp only [nrows]; rfl) (radialTable B.laterRadial)
      (radialTable (K.dataArray j D 0 K.M)) B.laterRadial 0 0
      (fun A Θ ↦ by rw [approxEval_oddRadial]; rfl)
      (fun A Θ ↦ by rw [approxEval_oddRadial]; rfl) hB.nonneg hB.rad
      (fun l hl i hi ↦ hlam 0 (by norm_num) 0 (by simp [groupSize]) l hl i hi) θ 1 (by simp)
      (fun l ↦ by rw [one_mul, hW]; exact oddAngularPart_zero_eq_laurent l θ)
      (hTa 0 (by norm_num) · θ) (fun l hl ↦ hSm 0 (by norm_num) l hl)
    have hsf : sinFactor 0 θ = 1 := by simp [sinFactor]
    dsimp only
    rw [hsf]
    exact this
  · have := abs_oddFactor_sub_cosPart_le hK hN hlit hp a 1 (g := 1) (t := 0) (A := 1)
      (βk := false) rfl rfl rfl (by simp only [nrows]; rfl) (polarTable B.laterPolar)
      (polarTable (K.dataArray j D 1 (K.M + 1))) B.laterPolar 2 2
      (fun A Θ ↦ by rw [approxEval_oddPolar]; rfl)
      (fun A Θ ↦ by rw [approxEval_oddPolar]; rfl) hB.nonneg hB.pol
      (fun l hl i hi ↦ hlam 1 (by norm_num) 0 (by simp [groupSize]) l hl i hi)
      θ (Real.sin θ) (Real.abs_sin_le_one θ)
      (fun l ↦ by rw [hW]; exact oddAngularPart_two_eq_laurent l θ)
      (hTa 2 (by norm_num) · θ) (fun l hl ↦ hSm 1 (by norm_num) l hl)
    have hsf : sinFactor 1 θ = Real.sin θ := by simp [sinFactor]
    dsimp only
    rw [hsf]
    exact this
  · have := abs_oddFactor_sub_cosPart_le hK hN hlit hp a 2 (g := 2) (t := 0) (A := 2)
      (βk := false) rfl rfl rfl (by simp only [nrows]; rfl) (swirlTable B.swirl)
      (swirlTable (K.dataArray j D 2 K.M)) B.swirl 4 5
      (fun A Θ ↦ by rw [approxEval_oddSwirl]; rfl)
      (fun A Θ ↦ by rw [approxEval_oddSwirl]; rfl) hB.nonneg hB.sw
      (fun l hl i hi ↦ hlam 2 (by norm_num) 0 (by simp [groupSize]) l hl i hi)
      θ (Real.sin θ) (Real.abs_sin_le_one θ)
      (fun l ↦ by rw [hW]; exact oddAngularPart_four_eq_laurent l θ)
      (hTa 4 (by norm_num) · θ) (fun l hl ↦ hSm 2 (by norm_num) l hl)
    have hsf : sinFactor 2 θ = Real.sin θ := by simp [sinFactor]
    dsimp only
    rw [hsf]
    exact this
  · have := abs_oddFactor_sub_cosPart_le hK hN hlit hp a 3 (g := 3) (t := 0) (A := 0)
      (βk := true) rfl rfl rfl (by simp only [nrows]; rfl) (radialTable B.laterRadial).dβ
      (radialTable (K.dataArray j D 0 K.M)).dβ B.laterRadial 0 0
      (fun A Θ ↦ by rw [approxEval_dβ_oddRadial]; rfl)
      (fun A Θ ↦ by rw [approxEval_dβ_oddRadial]; rfl) hB.nonneg hB.rad
      (fun l hl i hi ↦ hlam 3 (by norm_num) 0 (by simp [groupSize]) l hl i hi) θ 1 (by simp)
      (fun l ↦ by rw [one_mul, hW]; exact oddAngularPart_zero_eq_laurent l θ)
      (hTa 0 (by norm_num) · θ) (fun l hl ↦ hSm 3 (by norm_num) l hl)
    have hsf : sinFactor 3 θ = 1 := by simp [sinFactor]
    dsimp only
    rw [hsf]
    exact this
  · have := abs_oddFactor_sub_cosPart_le hK hN hlit hp a 4 (g := 4) (t := 0) (A := 1)
      (βk := true) rfl rfl rfl (by simp only [nrows]; rfl) (polarTable B.laterPolar).dβ
      (polarTable (K.dataArray j D 1 (K.M + 1))).dβ B.laterPolar 2 2
      (fun A Θ ↦ by rw [approxEval_dβ_oddPolar]; rfl)
      (fun A Θ ↦ by rw [approxEval_dβ_oddPolar]; rfl) hB.nonneg hB.pol
      (fun l hl i hi ↦ hlam 4 (by norm_num) 0 (by simp [groupSize]) l hl i hi)
      θ (Real.sin θ) (Real.abs_sin_le_one θ)
      (fun l ↦ by rw [hW]; exact oddAngularPart_two_eq_laurent l θ)
      (hTa 2 (by norm_num) · θ) (fun l hl ↦ hSm 4 (by norm_num) l hl)
    have hsf : sinFactor 4 θ = Real.sin θ := by simp [sinFactor]
    dsimp only
    rw [hsf]
    exact this
  · have := abs_oddFactor_sub_cosPart_le hK hN hlit hp a 5 (g := 5) (t := 0) (A := 2)
      (βk := true) rfl rfl rfl (by simp only [nrows]; rfl) (swirlTable B.swirl).dβ
      (swirlTable (K.dataArray j D 2 K.M)).dβ B.swirl 4 5
      (fun A Θ ↦ by rw [approxEval_dβ_oddSwirl]; rfl)
      (fun A Θ ↦ by rw [approxEval_dβ_oddSwirl]; rfl) hB.nonneg hB.sw
      (fun l hl i hi ↦ hlam 5 (by norm_num) 0 (by simp [groupSize]) l hl i hi)
      θ (Real.sin θ) (Real.abs_sin_le_one θ)
      (fun l ↦ by rw [hW]; exact oddAngularPart_four_eq_laurent l θ)
      (hTa 4 (by norm_num) · θ) (fun l hl ↦ hSm 5 (by norm_num) l hl)
    have hsf : sinFactor 5 θ = Real.sin θ := by simp [sinFactor]
    dsimp only
    rw [hsf]
    exact this
  · have := abs_oddFactor_sub_cosPart_le hK hN hlit hp a 6 (g := 0) (t := 1) (A := 0)
      (βk := false) rfl rfl rfl (by simp only [nrows]; rfl) (radialTable B.laterRadial).dθ
      (radialTable (K.dataArray j D 0 K.M)).dθ B.laterRadial 1 1
      (fun A Θ ↦ by rw [approxEval_dθ_oddRadial]; rfl)
      (fun A Θ ↦ by rw [approxEval_dθ_oddRadial]; rfl) hB.nonneg hB.rad
      (fun l hl i hi ↦ hlam 0 (by norm_num) 1 (by simp [groupSize]) l hl i hi)
      θ (Real.sin θ) (Real.abs_sin_le_one θ)
      (fun l ↦ by rw [hW]; exact oddAngularPart_one_eq_laurent l θ)
      (hTa 1 (by norm_num) · θ) (fun l hl ↦ hSm 0 (by norm_num) l hl)
    have hsf : sinFactor 6 θ = Real.sin θ := by simp [sinFactor]
    dsimp only
    rw [hsf]
    exact this
  · have := abs_oddFactor_sub_cosPart_le hK hN hlit hp a 7 (g := 1) (t := 1) (A := 1)
      (βk := false) rfl rfl rfl (by simp only [nrows]; rfl) (polarTable B.laterPolar).dθ
      (polarTable (K.dataArray j D 1 (K.M + 1))).dθ B.laterPolar 3 3
      (fun A Θ ↦ by rw [approxEval_dθ_oddPolar]; rfl)
      (fun A Θ ↦ by rw [approxEval_dθ_oddPolar]; rfl) hB.nonneg hB.pol
      (fun l hl i hi ↦ hlam 1 (by norm_num) 1 (by simp [groupSize]) l hl i hi) θ 1 (by simp)
      (fun l ↦ by rw [one_mul, hW]; exact oddAngularPart_three_eq_laurent l θ)
      (hTa 3 (by norm_num) · θ) (fun l hl ↦ hSm 1 (by norm_num) l hl)
    have hsf : sinFactor 7 θ = 1 := by simp [sinFactor]
    dsimp only
    rw [hsf]
    exact this
  · have := abs_oddFactor_sub_cosPart_le hK hN hlit hp a 8 (g := 2) (t := 1) (A := 2)
      (βk := false) rfl rfl rfl (by simp only [nrows]; rfl) (swirlTable B.swirl).dθ
      (swirlTable (K.dataArray j D 2 K.M)).dθ B.swirl 5 4
      (fun A Θ ↦ by rw [approxEval_dθ_oddSwirl]; rfl)
      (fun A Θ ↦ by rw [approxEval_dθ_oddSwirl]; rfl) hB.nonneg hB.sw
      (fun l hl i hi ↦ hlam 2 (by norm_num) 1 (by simp [groupSize]) l hl i hi) θ 1 (by simp)
      (fun l ↦ by rw [one_mul, hW]; exact oddAngularPart_five_eq_laurent l θ)
      (hTa 5 (by norm_num) · θ) (fun l hl ↦ hSm 2 (by norm_num) l hl)
    have hsf : sinFactor 8 θ = 1 := by simp [sinFactor]
    dsimp only
    rw [hsf]
    exact this
  · have := abs_oddFactor_sub_cosPart_le hK hN hlit hp a 9 (g := 2) (t := 0) (A := 2)
      (βk := false) rfl rfl rfl (by simp [nrows]) (divSinθ (swirlTable B.swirl))
      (divSinθ (swirlTable (K.dataArray j D 2 K.M))) B.swirl 6 5
      (fun A Θ ↦ by rw [approxEval_divSinθ_oddSwirl]; rfl)
      (fun A Θ ↦ by rw [approxEval_divSinθ_oddSwirl]; rfl) hB.nonneg hB.sw
      (fun l hl i hi ↦ hlam 2 (by norm_num) 0 (by simp [groupSize]) l hl i hi) θ 1 (by simp)
      (fun l ↦ by rw [one_mul, hW]; exact oddAngularPart_six_eq_laurent l θ)
      (hTa 6 (by norm_num) · θ) (fun l hl ↦ hSm 2 (by norm_num) l hl)
    have hsf : sinFactor 9 θ = 1 := by simp [sinFactor]
    dsimp only
    rw [hsf]
    exact this

/-! ### The bound of the first stages from the guards -/

/-- **The first stages of a field are within the guard of the stages**: if the six first-stage
vectors of the node `a` pass the guard of width `gS`, every first-stage value of the field
`j < F` is at most `slotBias gS` in absolute value. For all valid programs; it is the first step
of level 8's `abs_transportedValues_sub_partVec_le`. -/
theorem abs_stageOneVal_le_of_guard (hK : K.Valid Dmax Lmax) {j : ℕ} (hj : j < K.F) {a gS : ℕ}
    (hgS : gS < K.w₁)
    (hstage : ∀ A < 3, ∀ βk : Bool,
      signedGuardCheck K.w₁ gS (K.F * K.L) (K.stageOne a A βk) = true) :
    ∀ g < 6, ∀ l < K.L,
      |(K.stageOneVal a (groupArray g) (groupBeta g) (K.L * j + l) : ℝ)| ≤
        (slotBias gS : ℕ) := by
  intro g _ l hl
  have hk : K.L * j + l < K.F * K.L := by
    calc K.L * j + l < K.L * j + K.L := by omega
      _ = K.L * (j + 1) := by ring
      _ ≤ K.L * K.F := Nat.mul_le_mul_left _ hj
      _ = K.F * K.L := by ring
  have h := natAbs_signedSlot_le_of_signedGuardCheck hgS
    (hstage (groupArray g) (groupArray_lt g) (groupBeta g)) hk
  rw [signedSlot_stageOne hK a (groupArray_lt g) (groupBeta g) hk] at h
  rw [← Int.cast_abs, Int.abs_eq_natAbs]
  exact_mod_cast h

end LaurentKernel

end NavierStokes.Nonuniqueness.FiniteRank.Laurent
