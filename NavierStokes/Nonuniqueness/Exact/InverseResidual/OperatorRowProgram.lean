/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.InverseResidual.OperatorFormSound
public import NavierStokes.Nonuniqueness.Exact.InverseResidual.OperatorRowPolar
public import Upstream.PDEAtlas.Analysis.SpecialFunctions.Trigonometric.QuarterSinGramParity

/-!
# One mesh row of the program against the exact forms

## Motivation

The energy of the operator part of a residual of (4.77) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is a sum over the mesh rows of `τ V + P G + 2 M C`, with the three
moment forms of the exact coefficient rows. The row program computes three integers from
integer rows that are close to the exact rows. Is `τ V + P G + 2 M C` of the exact rows at most
the same kind of combination of the three integers, up to errors of second order in the
distance of the rows?

## The idea

Three steps. First, `polar_row_le` bounds `τ V + P G + 2 M C` by a combination of the three node
sums of the series of the rows of the program, with an error of second order. Second, the rows
of the program have no symmetry, so their series have a wrong part: a cosine row also has a
sine series. With the parity of the rows the sine rule is still exact on the product of two
cosine series less the product of the two sine series, which is the double sum of the entries
against the moments. The wrong series of a row of the program is the wrong series of its
difference from the exact row, because the exact row has none; so it is at most the distance
`ex` or `ey`, and its node sums are of second order. Third, the double sum of the entries
against the moments is the integer of the program up to the rounding of the moments at the even
offsets, which are the only ones that rows with these parities meet.

## Main results

* `nodeMean`, `abs_nodeMean_le`, `nodeMean_self_le` (scope: all functions): the sum over the
  nodes of the sine rule of a product, and its bound for bounded functions.
* `momentGram`, `nodeMean_cos_sub_sin` (scope: all rows with parities on two windows `T`, `S`,
  `T + S ≤ 2P`): the node sum of `C_φ C_ψ` less that of `S_φ S_ψ` is the double sum
  `momentGram T S φ ψ` against the moments.
* `abs_laurentSin_le_of_symm`, `abs_laurentCos_le_of_anti` (scope: all rows): the wrong series
  of a row near a symmetric (antisymmetric) row is at most the `ℓ¹` distance.
* `velNodeForm_le`, `pressNodeForm_le`, `abs_mixNodeForm_sub_le` (scope: all rows with
  parities near rows with the symmetries of the exact rows): the three node sums against the
  double sums, with `3 ex²`, `2 ey²`, `2 ex ey`.
* `scaledRow`, `OperatorKernel.abs_rowForm_sub_momentGram_le`,
  `OperatorKernel.abs_formsOf_fst_sub_momentGram_le`, `abs_formsOf_snd_fst_sub_momentGram_le`,
  `abs_formsOf_snd_snd_sub_momentGram_le` (scope: all program records with rounded moments, all
  integer rows with parities): the three integers of `formsOf` against the double sums of the
  real rows `c q / (a 2^g)`.
* `polarErr`, `polar_assemble`, `polar_program_row_le` (scope: all program records, all
  profiles, all even fields of nonzero scale, all tables of the class, all mesh rows, weights
  `τ ≥ 0`, `Pw ≥ 0`, any `Mw`, `c > 0`): `τ V + Pw G + 2 Mw C` of the exact rows is at most
  `(τ + c (τ² + Mw²)) V' + (Pw + c (Pw² + Mw²)) G' + (2 Mw + c (2 τ Mw + 2 Pw Mw)) C'` plus
  `polarErr`, with `V' = F₁ / 2^(2g+r₀) / a²`, `G' = F₂ / 2^(2g+r₀) / b²`,
  `C' = F₃ / 2^(2g+r₀) / (a b)` for the three integers `F` of the program.

## Relations

`polar_row_le`, `velNodeForm`, `pressNodeForm`, `mixNodeForm` (`OperatorRowPolar.lean`);
`PDE.Analysis.sum_quarterSinWeight_mul_cos_sub_sin`
(`Upstream/PDEAtlas/.../QuarterSinGramParity.lean`); `OperatorKernel.abs_rowForm_sub_le`,
`MomentSpec`, `formsOf_fst`, `formsOf_snd_fst`, `formsOf_snd_snd`, `formErr`
(`OperatorFormSound.lean`); PDEAtlas `laurentSin_eq_zero_of_symm`, `laurentCos_eq_zero_of_anti`,
`abs_laurentCos_sub_le'`, `abs_laurentSin_sub_le'` (`TrigLaurentParts.lean`);
`EvenResidual.evVelRow_shape`, `evPressRow0_shape`, `evPressRow1_shape`. The first two groups
of results are general and are candidates for PDEAtlas.

## What stays open

The hypotheses of `polar_program_row_le` are not proved here: the parity of the integer rows,
their distances from the exact rows, their sizes, and `MomentSpec` of the record. The sum over
the rows of the mesh is in `OperatorTotal.lean`.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact.InverseResidual

open PDE.Analysis Finset CAS.Analysis
open CAS.Numerics (zPack)
open NavierStokes.SpectralProfile (CandidateCoefficients)
open NavierStokes.Nonuniqueness.FiniteRank (DecayingCoefficients)
open NavierStokes.Nonuniqueness.FiniteRank.OddCoefficients (laurentEval)
open NavierStokes.Nonuniqueness.Determinant (betaNode thetaNode)
open NavierStokes.Nonuniqueness.EvenResidual

/-! ### Sums over the nodes of the sine rule -/

/-- The sum over the nodes `θ_n = nπ/(2P)` of the sine rule, with its weights, of the product
of two functions. -/
def nodeMean (P : ℕ) (f g : ℝ → ℝ) : ℝ :=
  ∑ n : Fin (P + 1), quarterSinWeight P n * (f (thetaNode P n) * g (thetaNode P n))

/-- The node sum of the product of two bounded functions is at most the product of the bounds:
the weights of the sine rule are positive and have the sum `1`. -/
theorem abs_nodeMean_le {P : ℕ} (hP : 0 < P) {f g : ℝ → ℝ} {a b : ℝ} (hf : ∀ θ, |f θ| ≤ a)
    (hg : ∀ θ, |g θ| ≤ b) : |nodeMean P f g| ≤ a * b := by
  have ha : 0 ≤ a := (abs_nonneg (f 0)).trans (hf 0)
  have h1 : ∀ n : Fin (P + 1),
      |quarterSinWeight P n * (f (thetaNode P n) * g (thetaNode P n))| ≤
        quarterSinWeight P n * (a * b) := fun n ↦ by
    have hw := (quarterSinWeight_pos hP n).le
    rw [abs_mul, abs_of_nonneg hw, abs_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (hf _) (hg _) (abs_nonneg _) ha) hw
  unfold nodeMean
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun n _ ↦ h1 n).trans (le_of_eq ?_))
  rw [← sum_mul, sum_quarterSinWeight hP, one_mul]

/-- The node sum of the square of a bounded function is at most the square of the bound. -/
theorem nodeMean_self_le {P : ℕ} (hP : 0 < P) {f : ℝ → ℝ} {a : ℝ} (hf : ∀ θ, |f θ| ≤ a) :
    nodeMean P f f ≤ a ^ 2 := by
  have h := abs_nodeMean_le hP hf hf
  rw [← pow_two] at h
  exact (le_abs_self _).trans h

/-- The double sum of two rows on the windows `T`, `S` against the moments of the sine rule:
`∑_{i ≤ 2T} ∑_{j ≤ 2S} φ_i ψ_j ν (i + j - (T + S))`. -/
def momentGram (T S : ℕ) (φ ψ : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range (2 * T + 1), ∑ j ∈ range (2 * S + 1),
    φ i * ψ j * quarterSinLaurentMoment (((i + j : ℕ) : ℤ) - ((T : ℤ) + S))

/-- **The sine rule on two rows with parities, as node sums.** For rows with entries at the
slots of the parities `r`, `s` on the windows `T`, `S`, with `r + s + T + S` even and
`T + S ≤ 2P`: the node sum of the product of the two cosine series less the node sum of the
product of the two sine series is the double sum of the entries against the moments. No
symmetry of the rows is used. -/
theorem nodeMean_cos_sub_sin {P T S r s : ℕ} (hP : 0 < P) (hTS : T + S ≤ 2 * P) {φ ψ : ℕ → ℝ}
    (hφ : HasLaurentParity r φ) (hψ : HasLaurentParity s ψ) (hpar : (r + s + T + S) % 2 = 0) :
    nodeMean P (laurentCos T φ) (laurentCos S ψ) - nodeMean P (laurentSin T φ) (laurentSin S ψ) =
      momentGram T S φ ψ := by
  unfold nodeMean
  rw [← sum_sub_distrib]
  refine Eq.trans (sum_congr rfl fun n _ ↦ ?_)
    (sum_quarterSinWeight_mul_cos_sub_sin hP hTS hφ hψ hpar)
  exact (mul_sub _ _ _).symm

/-- The sine series of a row is at most its `ℓ¹` distance from a symmetric row, at every `θ`:
a symmetric row has no sine series. -/
theorem abs_laurentSin_le_of_symm {T : ℕ} {φ ψ : ℕ → ℝ} (h : IsLaurentSymm T φ) (θ : ℝ) :
    |laurentSin T ψ θ| ≤ ∑ i ∈ range (2 * T + 1), |ψ i - φ i| := by
  have h1 := abs_laurentSin_sub_le' T ψ φ θ
  rw [laurentSin_eq_zero_of_symm h θ, sub_zero] at h1
  exact h1

/-- The cosine series of a row is at most its `ℓ¹` distance from an antisymmetric row, at every
`θ`: an antisymmetric row has no cosine series. -/
theorem abs_laurentCos_le_of_anti {T : ℕ} {φ ψ : ℕ → ℝ} (h : IsLaurentAnti T φ) (θ : ℝ) :
    |laurentCos T ψ θ| ≤ ∑ i ∈ range (2 * T + 1), |ψ i - φ i| := by
  have h1 := abs_laurentCos_sub_le' T ψ φ θ
  rw [laurentCos_eq_zero_of_anti h θ, sub_zero] at h1
  exact h1

/-! ### The three node sums of rows with parities -/

/-- The radial velocity node value of arbitrary rows is the cosine series of the row `0`. -/
theorem velRowNodeVal_zero (L K P : ℕ) (x : Fin 3 → ℕ → ℝ) (n : Fin (P + 1)) :
    velRowNodeVal L K P x n 0 = laurentCos (2 * L + 2 * K + 1) (x 0) (thetaNode P n) := by
  simp only [velRowNodeVal, evIsCos_zero, laurentEval, Bool.cond_true]

/-- The polar velocity node value of arbitrary rows is the sine series of the row `1`. -/
theorem velRowNodeVal_one (L K P : ℕ) (x : Fin 3 → ℕ → ℝ) (n : Fin (P + 1)) :
    velRowNodeVal L K P x n 1 = laurentSin (2 * L + 2 * K + 1) (x 1) (thetaNode P n) := by
  simp only [velRowNodeVal, evIsCos_one, laurentEval, Bool.cond_false]

/-- The azimuthal velocity node value of arbitrary rows is the sine series of the row `2`. -/
theorem velRowNodeVal_two (L K P : ℕ) (x : Fin 3 → ℕ → ℝ) (n : Fin (P + 1)) :
    velRowNodeVal L K P x n 2 = laurentSin (2 * L + 2 * K + 1) (x 2) (thetaNode P n) := by
  simp only [velRowNodeVal, evIsCos_two, laurentEval, Bool.cond_false]

/-- The node sum of the velocity rows: one cosine series and two sine series. -/
theorem velNodeForm_eq (L K P : ℕ) (x : Fin 3 → ℕ → ℝ) :
    velNodeForm L K P x =
      nodeMean P (laurentCos (2 * L + 2 * K + 1) (x 0)) (laurentCos (2 * L + 2 * K + 1) (x 0)) +
        nodeMean P (laurentSin (2 * L + 2 * K + 1) (x 1))
          (laurentSin (2 * L + 2 * K + 1) (x 1)) +
        nodeMean P (laurentSin (2 * L + 2 * K + 1) (x 2))
          (laurentSin (2 * L + 2 * K + 1) (x 2)) := by
  rw [velNodeForm, Fin.sum_univ_three]
  simp only [velRowNodeVal_zero, velRowNodeVal_one, velRowNodeVal_two, nodeMean]

/-- The node sum of the pressure rows: one cosine series and one sine series. -/
theorem pressNodeForm_eq (L P : ℕ) (y0 y1 : ℕ → ℝ) :
    pressNodeForm L P y0 y1 =
      nodeMean P (laurentCos (2 * L) y0) (laurentCos (2 * L) y0) +
        nodeMean P (laurentSin (2 * L) y1) (laurentSin (2 * L) y1) := by
  rw [pressNodeForm, Fin.sum_univ_three]
  simp only [pressRowNodeVal_zero, pressRowNodeVal_one, pressRowNodeVal_two, nodeMean,
    mul_zero, sum_const_zero, add_zero]

/-- The mixed node sum: the radial rows as cosine series and the polar rows as sine series. -/
theorem mixNodeForm_eq (L K P : ℕ) (x : Fin 3 → ℕ → ℝ) (y0 y1 : ℕ → ℝ) :
    mixNodeForm L K P x y0 y1 =
      nodeMean P (laurentCos (2 * L + 2 * K + 1) (x 0)) (laurentCos (2 * L) y0) +
        nodeMean P (laurentSin (2 * L + 2 * K + 1) (x 1)) (laurentSin (2 * L) y1) := by
  rw [mixNodeForm, Fin.sum_univ_three]
  simp only [velRowNodeVal_zero, velRowNodeVal_one, pressRowNodeVal_zero, pressRowNodeVal_one,
    pressRowNodeVal_two, nodeMean, mul_zero, sum_const_zero, add_zero]

/-- **The node sum of velocity rows with parities near rows with the symmetries.** Let `x 0` be
symmetric and `x 1`, `x 2` antisymmetric on the window `2L + 2K + 1`, let the rows `x' k` have
entries at slots of one parity each and lie within `ex` of `x k` in the `ℓ¹` distance, and let
`P ≥ 2K + 2L + 1`. Then the node sum of the three series of `x'` is at most the double sums
against the moments, with the signs `+ - -`, plus `3 ex²`. -/
theorem velNodeForm_le {L K P : ℕ} (hLP : 2 * K + 2 * L + 1 ≤ P) {x x' : Fin 3 → ℕ → ℝ}
    {rx : Fin 3 → ℕ} {ex : ℝ} (hs0 : IsLaurentSymm (2 * L + 2 * K + 1) (x 0))
    (hs1 : IsLaurentAnti (2 * L + 2 * K + 1) (x 1))
    (hs2 : IsLaurentAnti (2 * L + 2 * K + 1) (x 2)) (hp : ∀ k, HasLaurentParity (rx k) (x' k))
    (hx : ∀ k, ∑ q ∈ range (2 * (2 * L + 2 * K + 1) + 1), |x' k q - x k q| ≤ ex) :
    velNodeForm L K P x' ≤
      momentGram (2 * L + 2 * K + 1) (2 * L + 2 * K + 1) (x' 0) (x' 0) -
        momentGram (2 * L + 2 * K + 1) (2 * L + 2 * K + 1) (x' 1) (x' 1) -
        momentGram (2 * L + 2 * K + 1) (2 * L + 2 * K + 1) (x' 2) (x' 2) + 3 * ex ^ 2 := by
  have hP0 : 0 < P := by omega
  have hT : (2 * L + 2 * K + 1) + (2 * L + 2 * K + 1) ≤ 2 * P := by omega
  have e0 := nodeMean_cos_sub_sin hP0 hT (hp 0) (hp 0) (by omega)
  have e1 := nodeMean_cos_sub_sin hP0 hT (hp 1) (hp 1) (by omega)
  have e2 := nodeMean_cos_sub_sin hP0 hT (hp 2) (hp 2) (by omega)
  have w0 : nodeMean P (laurentSin (2 * L + 2 * K + 1) (x' 0))
      (laurentSin (2 * L + 2 * K + 1) (x' 0)) ≤ ex ^ 2 :=
    nodeMean_self_le hP0 fun θ ↦ (abs_laurentSin_le_of_symm hs0 θ).trans (hx 0)
  have w1 : nodeMean P (laurentCos (2 * L + 2 * K + 1) (x' 1))
      (laurentCos (2 * L + 2 * K + 1) (x' 1)) ≤ ex ^ 2 :=
    nodeMean_self_le hP0 fun θ ↦ (abs_laurentCos_le_of_anti hs1 θ).trans (hx 1)
  have w2 : nodeMean P (laurentCos (2 * L + 2 * K + 1) (x' 2))
      (laurentCos (2 * L + 2 * K + 1) (x' 2)) ≤ ex ^ 2 :=
    nodeMean_self_le hP0 fun θ ↦ (abs_laurentCos_le_of_anti hs2 θ).trans (hx 2)
  rw [velNodeForm_eq]
  linarith

/-- **The node sum of pressure rows with parities near rows with the symmetries.** Let `y0` be
symmetric and `y1` antisymmetric on the window `2L`, let `y0'`, `y1'` have entries at slots of
one parity each and lie within `ey` of `y0`, `y1` in the `ℓ¹` distance, and let `P ≥ 2L`,
`P > 0`. Then the node sum of the two series of `y0'`, `y1'` is at most the double sums against
the moments, with the signs `+ -`, plus `2 ey²`. -/
theorem pressNodeForm_le {L P : ℕ} (hLP : 2 * L ≤ P) (hP : 0 < P) {y0 y1 y0' y1' : ℕ → ℝ}
    {r0 r1 : ℕ} {ey : ℝ} (hs0 : IsLaurentSymm (2 * L) y0) (hs1 : IsLaurentAnti (2 * L) y1)
    (hp0 : HasLaurentParity r0 y0') (hp1 : HasLaurentParity r1 y1')
    (hy0 : ∑ q ∈ range (2 * (2 * L) + 1), |y0' q - y0 q| ≤ ey)
    (hy1 : ∑ q ∈ range (2 * (2 * L) + 1), |y1' q - y1 q| ≤ ey) :
    pressNodeForm L P y0' y1' ≤
      momentGram (2 * L) (2 * L) y0' y0' - momentGram (2 * L) (2 * L) y1' y1' + 2 * ey ^ 2 := by
  have hT : 2 * L + 2 * L ≤ 2 * P := by omega
  have e0 := nodeMean_cos_sub_sin hP hT hp0 hp0 (by omega)
  have e1 := nodeMean_cos_sub_sin hP hT hp1 hp1 (by omega)
  have w0 : nodeMean P (laurentSin (2 * L) y0') (laurentSin (2 * L) y0') ≤ ey ^ 2 :=
    nodeMean_self_le hP fun θ ↦ (abs_laurentSin_le_of_symm hs0 θ).trans hy0
  have w1 : nodeMean P (laurentCos (2 * L) y1') (laurentCos (2 * L) y1') ≤ ey ^ 2 :=
    nodeMean_self_le hP fun θ ↦ (abs_laurentCos_le_of_anti hs1 θ).trans hy1
  rw [pressNodeForm_eq]
  linarith

/-- **The mixed node sum of rows with parities near rows with the symmetries.** Let `x 0`, `y0`
be symmetric and `x 1`, `y1` antisymmetric on the windows `2L + 2K + 1` and `2L`, let the rows
`x' 0`, `x' 1` have entries at the odd slots and `y0'`, `y1'` at the even slots, within `ex`,
`ey` of the first rows in the `ℓ¹` distance, and let `P ≥ 2K + 2L + 1`. Then the mixed node sum
of the second rows differs from the double sums against the moments, with the signs `+ -`, by
at most `2 ex ey`. -/
theorem abs_mixNodeForm_sub_le {L K P : ℕ} (hLP : 2 * K + 2 * L + 1 ≤ P)
    {x x' : Fin 3 → ℕ → ℝ} {y0 y1 y0' y1' : ℕ → ℝ} {ex ey : ℝ}
    (hs0 : IsLaurentSymm (2 * L + 2 * K + 1) (x 0))
    (hs1 : IsLaurentAnti (2 * L + 2 * K + 1) (x 1)) (ht0 : IsLaurentSymm (2 * L) y0)
    (ht1 : IsLaurentAnti (2 * L) y1) (hp0 : HasLaurentParity 1 (x' 0))
    (hp1 : HasLaurentParity 1 (x' 1)) (hq0 : HasLaurentParity 0 y0')
    (hq1 : HasLaurentParity 0 y1')
    (hx0 : ∑ q ∈ range (2 * (2 * L + 2 * K + 1) + 1), |x' 0 q - x 0 q| ≤ ex)
    (hx1 : ∑ q ∈ range (2 * (2 * L + 2 * K + 1) + 1), |x' 1 q - x 1 q| ≤ ex)
    (hy0 : ∑ q ∈ range (2 * (2 * L) + 1), |y0' q - y0 q| ≤ ey)
    (hy1 : ∑ q ∈ range (2 * (2 * L) + 1), |y1' q - y1 q| ≤ ey) :
    |mixNodeForm L K P x' y0' y1' -
        (momentGram (2 * L + 2 * K + 1) (2 * L) (x' 0) y0' -
          momentGram (2 * L + 2 * K + 1) (2 * L) (x' 1) y1')| ≤ 2 * (ex * ey) := by
  have hP0 : 0 < P := by omega
  have hT : (2 * L + 2 * K + 1) + 2 * L ≤ 2 * P := by omega
  have e0 := nodeMean_cos_sub_sin hP0 hT hp0 hq0 (by omega)
  have e1 := nodeMean_cos_sub_sin hP0 hT hp1 hq1 (by omega)
  have w0 : |nodeMean P (laurentSin (2 * L + 2 * K + 1) (x' 0)) (laurentSin (2 * L) y0')| ≤
      ex * ey :=
    abs_nodeMean_le hP0 (fun θ ↦ (abs_laurentSin_le_of_symm hs0 θ).trans hx0)
      fun θ ↦ (abs_laurentSin_le_of_symm ht0 θ).trans hy0
  have w1 : |nodeMean P (laurentCos (2 * L + 2 * K + 1) (x' 1)) (laurentCos (2 * L) y1')| ≤
      ex * ey :=
    abs_nodeMean_le hP0 (fun θ ↦ (abs_laurentCos_le_of_anti hs1 θ).trans hx1)
      fun θ ↦ (abs_laurentCos_le_of_anti ht1 θ).trans hy1
  obtain ⟨l0, u0⟩ := abs_le.mp w0
  obtain ⟨l1, u1⟩ := abs_le.mp w1
  rw [mixNodeForm_eq, abs_le]
  constructor <;> linarith

/-! ### The integers of the program against the double sums -/

/-- The real row of an integer row: the entries over `a 2 ^ g`. -/
def scaledRow (a : ℝ) (g : ℕ) (c : ℕ → ℤ) : ℕ → ℝ := fun q ↦ (c q : ℝ) / (a * 2 ^ g)

/-- The real row of an integer row has the parity of the integer row. -/
theorem hasLaurentParity_scaledRow {r : ℕ} {c : ℕ → ℤ}
    (h : HasLaurentParity r fun q ↦ (c q : ℝ)) (a : ℝ) (g : ℕ) :
    HasLaurentParity r (scaledRow a g c) := by
  intro q hq
  refine h q fun h0 ↦ hq ?_
  have h1 : (c q : ℝ) = 0 := h0
  change (c q : ℝ) / (a * 2 ^ g) = 0
  rw [h1, zero_div]

/-- From `|X - s G| ≤ E` with `s > 0`: `|G - X / s| ≤ E / s`. -/
theorem abs_sub_div_le_of_abs_sub_mul_le {X G E s : ℝ} (hs : 0 < s) (h : |X - s * G| ≤ E) :
    |G - X / s| ≤ E / s := by
  obtain ⟨l, u⟩ := abs_le.mp h
  have h1 : G ≤ (X + E) / s := (le_div_iff₀ hs).mpr (by linarith)
  have h2 : (X - E) / s ≤ G := (div_le_iff₀ hs).mpr (by linarith)
  rw [add_div] at h1
  rw [sub_div] at h2
  rw [abs_le]
  constructor <;> linarith

namespace OperatorKernel

/-- **The form of the program of two integer rows with parities against their double sum.** For
a record with rounded moments (`MomentSpec`, grid `2 ^ -r₀`, distance `η`), integer rows `c`,
`d` on the windows `Tx`, `Ty` with entries at slots of the parities `rx`, `ry`,
`rx + ry + Tx + Ty` even, sums of absolute values at most `Sx`, `Sy`, and nonzero `a`, `b`: the
form of the program over `2 ^ (2g + r₀)` is within `η (Sx / 2^g) (Sy / 2^g)` of `a b` times the
double sum of the real rows `c q / (a 2^g)`, `d q / (b 2^g)` against the moments. -/
theorem abs_rowForm_sub_momentGram_le (K : OperatorKernel) {Tx Ty r₀ g rx ry : ℕ}
    {c d u : ℕ → ℤ} {Sx Sy : ℤ} {a b η : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hW : 0 < K.W)
    (hT : Tx + Ty ≤ K.Tm) (hm : K.MomentSpec u r₀ η)
    (hpc : HasLaurentParity rx fun q ↦ (c q : ℝ)) (hpd : HasLaurentParity ry fun q ↦ (d q : ℝ))
    (hpar : (rx + ry + Tx + Ty) % 2 = 0) (hSx : ∑ i ∈ range (2 * Tx + 1), |c i| ≤ Sx)
    (hSy : ∑ j ∈ range (2 * Ty + 1), |d j| ≤ Sy) (hfit : Sx * Sy * 2 ^ r₀ < 2 ^ (K.W - 1)) :
    |(K.rowForm Tx Ty (zPack K.W (2 * Tx + 1) c) (zPack K.W (2 * Ty + 1) d) : ℝ) /
          2 ^ (2 * g + r₀) - a * b * momentGram Tx Ty (scaledRow a g c) (scaledRow b g d)| ≤
      η * ((Sx : ℝ) / 2 ^ g * ((Sy : ℝ) / 2 ^ g)) := by
  have hc0 : ∀ i < 2 * Tx + 1, |(c i : ℝ) / 2 ^ g - a * scaledRow a g c i| ≤ 0 := fun i _ ↦ by
    have e : (c i : ℝ) / 2 ^ g - a * scaledRow a g c i = 0 := by
      change (c i : ℝ) / 2 ^ g - a * ((c i : ℝ) / (a * 2 ^ g)) = 0
      rw [← mul_div_assoc, mul_div_mul_left _ _ ha, sub_self]
    exact le_of_eq (by rw [e, abs_zero])
  have hd0 : ∀ j < 2 * Ty + 1, |(d j : ℝ) / 2 ^ g - b * scaledRow b g d j| ≤ 0 := fun j _ ↦ by
    have e : (d j : ℝ) / 2 ^ g - b * scaledRow b g d j = 0 := by
      change (d j : ℝ) / 2 ^ g - b * ((d j : ℝ) / (b * 2 ^ g)) = 0
      rw [← mul_div_assoc, mul_div_mul_left _ _ hb, sub_self]
    exact le_of_eq (by rw [e, abs_zero])
  have h := K.abs_rowForm_sub_le (x := scaledRow a g c) (y := scaledRow b g d)
    (cen := (Tx : ℤ) + Ty) hW hT rfl hm (hasLaurentParity_scaledRow hpc a g)
    (hasLaurentParity_scaledRow hpd b g) hpar hc0 hd0 hSx hSy hfit
  have e : formErr (2 * Tx + 1) (2 * Ty + 1) 0 0 ((Sx : ℝ) / 2 ^ g) ((Sy : ℝ) / 2 ^ g) η =
      η * ((Sx : ℝ) / 2 ^ g * ((Sy : ℝ) / 2 ^ g)) := by
    unfold formErr
    ring
  rw [e] at h
  exact h

/-- **The first integer of the program against the double sums of the velocity rows.** For a
record of the sizes `L`, `Kp` with rounded moments and `2 (2L + 2Kp + 1) ≤ Tm`, integer rows
`cx k` with a parity each and sums of absolute values at most `S`, and `a ≠ 0`: the first number
of `formsOf` over `2 ^ (2g + r₀)` is within `3 η (S / 2^g)²` of `a²` times the double sums of
the real rows `cx k q / (a 2^g)`, with the signs `+ - -`. -/
theorem abs_formsOf_fst_sub_momentGram_le (K : OperatorKernel) {L Kp r₀ g : ℕ} {u : ℕ → ℤ}
    {η a : ℝ} {S : ℤ} {cx : Fin 3 → ℕ → ℤ} {rx : Fin 3 → ℕ} (ha : a ≠ 0) (hL : K.L = L)
    (hK : K.K = Kp) (hW : 0 < K.W) (hTm : 2 * (2 * L + 2 * Kp + 1) ≤ K.Tm)
    (hm : K.MomentSpec u r₀ η) (hp : ∀ k, HasLaurentParity (rx k) fun q ↦ (cx k q : ℝ))
    (hS : ∀ k, ∑ q ∈ range (2 * (2 * L + 2 * Kp + 1) + 1), |cx k q| ≤ S)
    (hfit : S * S * 2 ^ r₀ < 2 ^ (K.W - 1)) (y0 y1 : ℤ) :
    |((K.formsOf (zPack K.W (2 * (2 * L + 2 * Kp + 1) + 1) (cx 0))
            (zPack K.W (2 * (2 * L + 2 * Kp + 1) + 1) (cx 1))
            (zPack K.W (2 * (2 * L + 2 * Kp + 1) + 1) (cx 2)) y0 y1).1 : ℝ) /
          2 ^ (2 * g + r₀) -
        a ^ 2 * (momentGram (2 * L + 2 * Kp + 1) (2 * L + 2 * Kp + 1) (scaledRow a g (cx 0))
            (scaledRow a g (cx 0)) -
          momentGram (2 * L + 2 * Kp + 1) (2 * L + 2 * Kp + 1) (scaledRow a g (cx 1))
            (scaledRow a g (cx 1)) -
          momentGram (2 * L + 2 * Kp + 1) (2 * L + 2 * Kp + 1) (scaledRow a g (cx 2))
            (scaledRow a g (cx 2)))| ≤
      3 * (η * ((S : ℝ) / 2 ^ g * ((S : ℝ) / 2 ^ g))) := by
  subst hL hK
  have key : ∀ k : Fin 3,
      |(K.rowForm (2 * K.L + 2 * K.K + 1) (2 * K.L + 2 * K.K + 1)
              (zPack K.W (2 * (2 * K.L + 2 * K.K + 1) + 1) (cx k))
              (zPack K.W (2 * (2 * K.L + 2 * K.K + 1) + 1) (cx k)) : ℝ) /
            2 ^ (2 * g + r₀) -
          a * a * momentGram (2 * K.L + 2 * K.K + 1) (2 * K.L + 2 * K.K + 1)
            (scaledRow a g (cx k)) (scaledRow a g (cx k))| ≤
        η * ((S : ℝ) / 2 ^ g * ((S : ℝ) / 2 ^ g)) := fun k ↦
    K.abs_rowForm_sub_momentGram_le ha ha hW (by omega) hm (hp k) (hp k) (by omega) (hS k)
      (hS k) hfit
  obtain ⟨l0, u0⟩ := abs_le.mp (key 0)
  obtain ⟨l1, u1⟩ := abs_le.mp (key 1)
  obtain ⟨l2, u2⟩ := abs_le.mp (key 2)
  rw [formsOf_fst, tX_eq, Int.cast_sub, Int.cast_sub, sub_div, sub_div, pow_two a, abs_le]
  constructor <;> linarith

/-- **The second integer of the program against the double sums of the pressure rows.** For a
record of the size `L` with rounded moments and `2 (2L) ≤ Tm`, integer rows `cy0`, `cy1` with a
parity each and sums of absolute values at most `S`, and `b ≠ 0`: the second number of `formsOf`
over `2 ^ (2g + r₀)` is within `2 η (S / 2^g)²` of `b²` times the double sums of the real rows
`cy q / (b 2^g)`, with the signs `+ -`. -/
theorem abs_formsOf_snd_fst_sub_momentGram_le (K : OperatorKernel) {L r₀ g r0 r1 : ℕ}
    {u : ℕ → ℤ} {η b : ℝ} {S : ℤ} {cy0 cy1 : ℕ → ℤ} (hb : b ≠ 0) (hL : K.L = L)
    (hW : 0 < K.W) (hTm : 2 * (2 * L) ≤ K.Tm) (hm : K.MomentSpec u r₀ η)
    (hp0 : HasLaurentParity r0 fun q ↦ (cy0 q : ℝ))
    (hp1 : HasLaurentParity r1 fun q ↦ (cy1 q : ℝ))
    (hS0 : ∑ q ∈ range (2 * (2 * L) + 1), |cy0 q| ≤ S)
    (hS1 : ∑ q ∈ range (2 * (2 * L) + 1), |cy1 q| ≤ S)
    (hfit : S * S * 2 ^ r₀ < 2 ^ (K.W - 1)) (x0 x1 x2 : ℤ) :
    |((K.formsOf x0 x1 x2 (zPack K.W (2 * (2 * L) + 1) cy0)
            (zPack K.W (2 * (2 * L) + 1) cy1)).2.1 : ℝ) / 2 ^ (2 * g + r₀) -
        b ^ 2 * (momentGram (2 * L) (2 * L) (scaledRow b g cy0) (scaledRow b g cy0) -
          momentGram (2 * L) (2 * L) (scaledRow b g cy1) (scaledRow b g cy1))| ≤
      2 * (η * ((S : ℝ) / 2 ^ g * ((S : ℝ) / 2 ^ g))) := by
  subst hL
  have h0 := K.abs_rowForm_sub_momentGram_le (Tx := 2 * K.L) (Ty := 2 * K.L) (g := g) hb hb hW
    (by omega) hm hp0 hp0 (by omega) hS0 hS0 hfit
  have h1 := K.abs_rowForm_sub_momentGram_le (Tx := 2 * K.L) (Ty := 2 * K.L) (g := g) hb hb hW
    (by omega) hm hp1 hp1 (by omega) hS1 hS1 hfit
  obtain ⟨l0, u0⟩ := abs_le.mp h0
  obtain ⟨l1, u1⟩ := abs_le.mp h1
  rw [formsOf_snd_fst, tY_eq, Int.cast_sub, sub_div, pow_two b, abs_le]
  constructor <;> linarith

/-- **The third integer of the program against the mixed double sums.** For a record of the
sizes `L`, `Kp` with rounded moments and `4L + 2Kp + 1 ≤ Tm`, integer velocity rows `cx0`, `cx1`
with entries at the odd slots, integer pressure rows `cy0`, `cy1` with entries at the even
slots, sums of absolute values at most `Sx`, `Sy`, and nonzero `a`, `b`: the third number of
`formsOf` over `2 ^ (2g + r₀)` is within `2 η (Sx / 2^g) (Sy / 2^g)` of `a b` times the double
sums of the real rows, with the signs `+ -`. -/
theorem abs_formsOf_snd_snd_sub_momentGram_le (K : OperatorKernel) {L Kp r₀ g : ℕ}
    {u : ℕ → ℤ} {η a b : ℝ} {Sx Sy : ℤ} {cx0 cx1 cy0 cy1 : ℕ → ℤ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hL : K.L = L) (hK : K.K = Kp) (hW : 0 < K.W) (hTm : 4 * L + 2 * Kp + 1 ≤ K.Tm)
    (hm : K.MomentSpec u r₀ η) (hp0 : HasLaurentParity 1 fun q ↦ (cx0 q : ℝ))
    (hp1 : HasLaurentParity 1 fun q ↦ (cx1 q : ℝ))
    (hq0 : HasLaurentParity 0 fun q ↦ (cy0 q : ℝ))
    (hq1 : HasLaurentParity 0 fun q ↦ (cy1 q : ℝ))
    (hSx0 : ∑ q ∈ range (2 * (2 * L + 2 * Kp + 1) + 1), |cx0 q| ≤ Sx)
    (hSx1 : ∑ q ∈ range (2 * (2 * L + 2 * Kp + 1) + 1), |cx1 q| ≤ Sx)
    (hSy0 : ∑ q ∈ range (2 * (2 * L) + 1), |cy0 q| ≤ Sy)
    (hSy1 : ∑ q ∈ range (2 * (2 * L) + 1), |cy1 q| ≤ Sy)
    (hfit : Sx * Sy * 2 ^ r₀ < 2 ^ (K.W - 1)) (x2 : ℤ) :
    |((K.formsOf (zPack K.W (2 * (2 * L + 2 * Kp + 1) + 1) cx0)
            (zPack K.W (2 * (2 * L + 2 * Kp + 1) + 1) cx1) x2
            (zPack K.W (2 * (2 * L) + 1) cy0) (zPack K.W (2 * (2 * L) + 1) cy1)).2.2 : ℝ) /
          2 ^ (2 * g + r₀) -
        a * b * (momentGram (2 * L + 2 * Kp + 1) (2 * L) (scaledRow a g cx0)
            (scaledRow b g cy0) -
          momentGram (2 * L + 2 * Kp + 1) (2 * L) (scaledRow a g cx1) (scaledRow b g cy1))| ≤
      2 * (η * ((Sx : ℝ) / 2 ^ g * ((Sy : ℝ) / 2 ^ g))) := by
  subst hL hK
  have h0 := K.abs_rowForm_sub_momentGram_le (Tx := 2 * K.L + 2 * K.K + 1) (Ty := 2 * K.L)
    (g := g) ha hb hW (by omega) hm hp0 hq0 (by omega) hSx0 hSy0 hfit
  have h1 := K.abs_rowForm_sub_momentGram_le (Tx := 2 * K.L + 2 * K.K + 1) (Ty := 2 * K.L)
    (g := g) ha hb hW (by omega) hm hp1 hq1 (by omega) hSx1 hSy1 hfit
  obtain ⟨l0, u0⟩ := abs_le.mp h0
  obtain ⟨l1, u1⟩ := abs_le.mp h1
  rw [formsOf_snd_snd, tX_eq, tY_eq, Int.cast_sub, sub_div, abs_le]
  constructor <;> linarith

end OperatorKernel

/-! ### One mesh row of a field -/

/-- The error of the bound of one mesh row: the coefficients `τ + c (τ² + Mw²)`,
`Pw + c (Pw² + Mw²)` and `|2 Mw + c (2 τ Mw + 2 Pw Mw)|` of the three forms times the errors
`εV + 3 ex²`, `εG + 2 ey²`, `εC + 2 ex ey` of the three forms of the rows of the program (the
rounding of the moments and the wrong series), plus the term of second order of the
polarization, `(1 / c + τ + |Mw|) 3 ex² + (1 / c + Pw + |Mw|) 3 ey²`. -/
def polarErr (τ Pw Mw c ex ey εV εG εC : ℝ) : ℝ :=
  (τ + c * (τ ^ 2 + Mw ^ 2)) * (εV + 3 * ex ^ 2) +
    (Pw + c * (Pw ^ 2 + Mw ^ 2)) * (εG + 2 * ey ^ 2) +
    |2 * Mw + c * (2 * τ * Mw + 2 * Pw * Mw)| * (εC + 2 * (ex * ey)) +
    ((1 / c + τ + |Mw|) * (3 * ex ^ 2) + (1 / c + Pw + |Mw|) * (3 * ey ^ 2))

/-- **The three steps of one row, for real numbers.** If `Q` is at most the combination of
`VN`, `GN`, `CN` with the coefficients of the polarization plus its term of second order, if
`VN ≤ Vg + 3 ex²`, `GN ≤ Gg + 2 ey²`, `|CN - Cg| ≤ 2 ex ey`, and if `Vg`, `Gg`, `Cg` are within
`εV`, `εG`, `εC` of `V'`, `G'`, `C'`, then `Q` is at most the same combination of `V'`, `G'`,
`C'` plus `polarErr`. -/
theorem polar_assemble {τ Pw Mw c ex ey Q VN GN CN Vg Gg Cg V' G' C' εV εG εC : ℝ}
    (hτ : 0 ≤ τ) (hPw : 0 ≤ Pw) (hc : 0 < c)
    (h1 : Q ≤ (τ + c * (τ ^ 2 + Mw ^ 2)) * VN + (Pw + c * (Pw ^ 2 + Mw ^ 2)) * GN +
      (2 * Mw + c * (2 * τ * Mw + 2 * Pw * Mw)) * CN +
      ((1 / c + τ + |Mw|) * (3 * ex ^ 2) + (1 / c + Pw + |Mw|) * (3 * ey ^ 2)))
    (hV : VN ≤ Vg + 3 * ex ^ 2) (hG : GN ≤ Gg + 2 * ey ^ 2) (hC : |CN - Cg| ≤ 2 * (ex * ey))
    (gV : |Vg - V'| ≤ εV) (gG : |Gg - G'| ≤ εG) (gC : |Cg - C'| ≤ εC) :
    Q ≤ (τ + c * (τ ^ 2 + Mw ^ 2)) * V' + (Pw + c * (Pw ^ 2 + Mw ^ 2)) * G' +
      (2 * Mw + c * (2 * τ * Mw + 2 * Pw * Mw)) * C' + polarErr τ Pw Mw c ex ey εV εG εC := by
  have haV : 0 ≤ τ + c * (τ ^ 2 + Mw ^ 2) := by positivity
  have haG : 0 ≤ Pw + c * (Pw ^ 2 + Mw ^ 2) := by positivity
  have uV := (abs_le.mp gV).2
  have uG := (abs_le.mp gG).2
  obtain ⟨lC, uC⟩ := abs_le.mp gC
  obtain ⟨lN, uN⟩ := abs_le.mp hC
  have hV2 : VN ≤ V' + (εV + 3 * ex ^ 2) := by linarith
  have hG2 : GN ≤ G' + (εG + 2 * ey ^ 2) := by linarith
  have hC2 : |CN - C'| ≤ εC + 2 * (ex * ey) := abs_le.mpr ⟨by linarith, by linarith⟩
  have pV := mul_le_mul_of_nonneg_left hV2 haV
  have pG := mul_le_mul_of_nonneg_left hG2 haG
  have pC : (2 * Mw + c * (2 * τ * Mw + 2 * Pw * Mw)) * (CN - C') ≤
      |2 * Mw + c * (2 * τ * Mw + 2 * Pw * Mw)| * (εC + 2 * (ex * ey)) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hC2 (abs_nonneg _)
  unfold polarErr
  linarith

section Row

variable {M L N Kp : ℕ} (B : DecayingCoefficients M L) (A : CandidateCoefficients N Kp)
  {p : Fin 3 → TrigPoly2 (2 * N + 2 * M + 6) (2 * Kp + 2 * L + 1) ℝ}
  {pr : Fin 3 → ℝ → ℕ → ℝ}

/-- **One mesh row of one field of the program against the exact forms.** Let the record have
the sizes `L`, `Kp` of the field `B` and of the profile `A`, rounded moments (`MomentSpec`,
grid `2 ^ -r₀`, distance `η`) and `2 (2L + 2Kp + 1) ≤ Tm`. Let the integer rows `cx k`, `cy0`,
`cy1` have the parities of the exact rows, sums of absolute values at most `Sx`, `Sy` that fit
the slots, and let the real rows `cx k q / (a 2^g)`, `cy q / (b 2^g)` lie within `ex`, `ey` of
the exact velocity and pressure rows at the mesh row `β_i`, in the `ℓ¹` distance. Let `F` be
the three integers of `formsOf` of the five packed rows. Then, for weights `τ ≥ 0`, `Pw ≥ 0`,
any `Mw`, and `c > 0`, with `D = 2 ^ (2g + r₀)`:
`τ V + Pw G + 2 Mw C ≤ (τ + c (τ² + Mw²)) F₁ / D / a² + (Pw + c (Pw² + Mw²)) F₂ / D / b² +
(2 Mw + c (2 τ Mw + 2 Pw Mw)) F₃ / D / (a b) + polarErr`, where `polarErr` has
`εV = 3 η (Sx / 2^g)² / a²`, `εG = 2 η (Sy / 2^g)² / b²` and
`εC = 2 η (Sx / 2^g) (Sy / 2^g) / (a b)`. -/
theorem polar_program_row_le (K : OperatorKernel) (hs : B.scale ≠ 0) (hp : TableRows p pr)
    {P : ℕ} (hLP : 2 * Kp + 2 * L + 1 ≤ P) (Nn : ℕ) (i : Fin (Nn + 1)) (hL : K.L = L)
    (hK : K.K = Kp) (hW : 0 < K.W) (hTm : 2 * (2 * L + 2 * Kp + 1) ≤ K.Tm) {u : ℕ → ℤ}
    {r₀ g : ℕ} {η a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hm : K.MomentSpec u r₀ η)
    {cx : Fin 3 → ℕ → ℤ} {cy0 cy1 : ℕ → ℤ} {Sx Sy : ℤ}
    (hpx : ∀ k, HasLaurentParity (evParity k) fun q ↦ (cx k q : ℝ))
    (hpy0 : HasLaurentParity 0 fun q ↦ (cy0 q : ℝ))
    (hpy1 : HasLaurentParity 0 fun q ↦ (cy1 q : ℝ))
    (hSx : ∀ k, ∑ q ∈ range (2 * (2 * L + 2 * Kp + 1) + 1), |cx k q| ≤ Sx)
    (hSy0 : ∑ q ∈ range (2 * (2 * L) + 1), |cy0 q| ≤ Sy)
    (hSy1 : ∑ q ∈ range (2 * (2 * L) + 1), |cy1 q| ≤ Sy)
    (hfxx : Sx * Sx * 2 ^ r₀ < 2 ^ (K.W - 1)) (hfyy : Sy * Sy * 2 ^ r₀ < 2 ^ (K.W - 1))
    (hfxy : Sx * Sy * 2 ^ r₀ < 2 ^ (K.W - 1)) {ex ey : ℝ}
    (hx : ∀ k, ∑ q ∈ range (2 * (2 * L + 2 * Kp + 1) + 1),
      |scaledRow a g (cx k) q - evVelRow B A pr k (betaNode Nn i) q| ≤ ex)
    (hy0 : ∑ q ∈ range (2 * (2 * L) + 1),
      |scaledRow b g cy0 q - evPressRow0 B (betaNode Nn i) q| ≤ ey)
    (hy1 : ∑ q ∈ range (2 * (2 * L) + 1),
      |scaledRow b g cy1 q - evPressRow1 B (betaNode Nn i) q| ≤ ey)
    {F : ℤ × ℤ × ℤ}
    (hF : F = K.formsOf (zPack K.W (2 * (2 * L + 2 * Kp + 1) + 1) (cx 0))
      (zPack K.W (2 * (2 * L + 2 * Kp + 1) + 1) (cx 1))
      (zPack K.W (2 * (2 * L + 2 * Kp + 1) + 1) (cx 2)) (zPack K.W (2 * (2 * L) + 1) cy0)
      (zPack K.W (2 * (2 * L) + 1) cy1))
    {τ Pw Mw c : ℝ} (hτ : 0 ≤ τ) (hPw : 0 ≤ Pw) (hc : 0 < c) :
    τ * velRowForm B A pr (betaNode Nn i) + Pw * pressRowForm B (betaNode Nn i) +
        2 * Mw * mixRowForm B A pr (betaNode Nn i) ≤
      (τ + c * (τ ^ 2 + Mw ^ 2)) * ((F.1 : ℝ) / 2 ^ (2 * g + r₀) / a ^ 2) +
        (Pw + c * (Pw ^ 2 + Mw ^ 2)) * ((F.2.1 : ℝ) / 2 ^ (2 * g + r₀) / b ^ 2) +
        (2 * Mw + c * (2 * τ * Mw + 2 * Pw * Mw)) *
          ((F.2.2 : ℝ) / 2 ^ (2 * g + r₀) / (a * b)) +
        polarErr τ Pw Mw c ex ey (3 * (η * ((Sx : ℝ) / 2 ^ g * ((Sx : ℝ) / 2 ^ g))) / a ^ 2)
          (2 * (η * ((Sy : ℝ) / 2 ^ g * ((Sy : ℝ) / 2 ^ g))) / b ^ 2)
          (2 * (η * ((Sx : ℝ) / 2 ^ g * ((Sy : ℝ) / 2 ^ g))) / (a * b)) := by
  subst hF
  -- the symmetries of the exact rows
  have hs0 : IsLaurentSymm (2 * L + 2 * Kp + 1) (evVelRow B A pr 0 (betaNode Nn i)) := by
    have h := (evVelRow_shape B A hp 0 (betaNode Nn i)).1
    rw [evIsCos_zero] at h
    exact h
  have hs1 : IsLaurentAnti (2 * L + 2 * Kp + 1) (evVelRow B A pr 1 (betaNode Nn i)) := by
    have h := (evVelRow_shape B A hp 1 (betaNode Nn i)).1
    rw [evIsCos_one] at h
    exact h
  have hs2 : IsLaurentAnti (2 * L + 2 * Kp + 1) (evVelRow B A pr 2 (betaNode Nn i)) := by
    have h := (evVelRow_shape B A hp 2 (betaNode Nn i)).1
    rw [evIsCos_two] at h
    exact h
  have ht0 := (evPressRow0_shape B (betaNode Nn i)).1
  have ht1 := (evPressRow1_shape B (betaNode Nn i)).1
  -- the parities of the rows of the program
  have hc0 : HasLaurentParity 1 fun q ↦ (cx 0 q : ℝ) := by
    have h := hpx 0
    rwa [evParity_zero] at h
  have hc1 : HasLaurentParity 1 fun q ↦ (cx 1 q : ℝ) := by
    have h := hpx 1
    rwa [evParity_one] at h
  have hqx : ∀ k, HasLaurentParity (evParity k) (scaledRow a g (cx k)) := fun k ↦
    hasLaurentParity_scaledRow (hpx k) a g
  have hq0 := hasLaurentParity_scaledRow hc0 a g
  have hq1 := hasLaurentParity_scaledRow hc1 a g
  have hr0 := hasLaurentParity_scaledRow hpy0 b g
  have hr1 := hasLaurentParity_scaledRow hpy1 b g
  -- 1. the polarization against the node sums of the rows of the program
  have hx' : ∀ k, ∑ q ∈ range (2 * (2 * L + 2 * Kp + 1) + 1),
      |evVelRow B A pr k (betaNode Nn i) q - scaledRow a g (cx k) q| ≤ ex := fun k ↦
    le_trans (le_of_eq (sum_congr rfl fun q _ ↦ abs_sub_comm _ _)) (hx k)
  have hy0' : ∑ q ∈ range (2 * (2 * L) + 1),
      |evPressRow0 B (betaNode Nn i) q - scaledRow b g cy0 q| ≤ ey :=
    le_trans (le_of_eq (sum_congr rfl fun q _ ↦ abs_sub_comm _ _)) hy0
  have hy1' : ∑ q ∈ range (2 * (2 * L) + 1),
      |evPressRow1 B (betaNode Nn i) q - scaledRow b g cy1 q| ≤ ey :=
    le_trans (le_of_eq (sum_congr rfl fun q _ ↦ abs_sub_comm _ _)) hy1
  have h1 := polar_row_le B A hs hp hLP Nn i (Mw := Mw) hτ hPw hc
    (fun k ↦ scaledRow a g (cx k)) (scaledRow b g cy0) (scaledRow b g cy1) hx' hy0' hy1'
  -- 2. the node sums against the double sums with the moments
  have hV := velNodeForm_le (x := fun k ↦ evVelRow B A pr k (betaNode Nn i))
    (x' := fun k ↦ scaledRow a g (cx k)) hLP hs0 hs1 hs2 hqx hx
  have hG := pressNodeForm_le (P := P) (by omega) (by omega) ht0 ht1 hr0 hr1 hy0 hy1
  have hC := abs_mixNodeForm_sub_le (x := fun k ↦ evVelRow B A pr k (betaNode Nn i))
    (x' := fun k ↦ scaledRow a g (cx k)) hLP hs0 hs1 ht0 ht1 hq0 hq1 hr0 hr1 (hx 0) (hx 1) hy0
    hy1
  -- 3. the double sums against the integers of the program
  have gV := abs_sub_div_le_of_abs_sub_mul_le (pow_pos ha 2)
    (K.abs_formsOf_fst_sub_momentGram_le (g := g) (rx := evParity) ha.ne' hL hK hW hTm hm hpx
      hSx hfxx (zPack K.W (2 * (2 * L) + 1) cy0) (zPack K.W (2 * (2 * L) + 1) cy1))
  have gG := abs_sub_div_le_of_abs_sub_mul_le (pow_pos hb 2)
    (K.abs_formsOf_snd_fst_sub_momentGram_le (g := g) hb.ne' hL hW (by omega) hm hpy0 hpy1 hSy0
      hSy1 hfyy (zPack K.W (2 * (2 * L + 2 * Kp + 1) + 1) (cx 0))
      (zPack K.W (2 * (2 * L + 2 * Kp + 1) + 1) (cx 1))
      (zPack K.W (2 * (2 * L + 2 * Kp + 1) + 1) (cx 2)))
  have gC := abs_sub_div_le_of_abs_sub_mul_le (mul_pos ha hb)
    (K.abs_formsOf_snd_snd_sub_momentGram_le (g := g) ha.ne' hb.ne' hL hK hW (by omega) hm hc0
      hc1 hpy0 hpy1 (hSx 0) (hSx 1) hSy0 hSy1 hfxy
      (zPack K.W (2 * (2 * L + 2 * Kp + 1) + 1) (cx 2)))
  exact polar_assemble hτ hPw hc h1 hV hG hC gV gG gC

end Row

end NavierStokes.Nonuniqueness.Exact.InverseResidual
