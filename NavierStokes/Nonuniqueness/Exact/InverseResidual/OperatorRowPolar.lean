/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.InverseResidual.OperatorRowForms
public import PDE.Analysis.SpecialFunctions.Trigonometric.TrigLaurentParts
public import PDE.Analysis.Scalar.Inequalities

/-!
# The split form of one mesh row around a second pair of rows

## Motivation

The energy of the operator part of a residual of (4.77) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is a sum over the mesh rows `β_i` of `τ V + P G + 2 M C`, with the
three moment forms `V`, `G`, `C` of the exact coefficient rows. The three sums over the mesh
cancel to many digits, so a bound of each form by itself is useless. How far is the combination
`τ V + P G + 2 M C` of the exact rows above the same combination of a second pair of rows that
is close to the exact rows, to second order in the distance?

## The idea

The three forms are sums over the nodes `θ_n` of the sine rule, with positive weights of total
mass `1`, of `x²`, `y²` and `x y` for the node values `x`, `y` of the velocity and of the
pressure. At one node, with second values `x'`, `y'`,

`τ x² + P y² + 2 M x y - (τ x'² + P y'² + 2 M x' y') = 2 (τ x' + M y') (x - x') +
2 (P y' + M x') (y - y') + τ (x - x')² + P (y - y')² + 2 M (x - x') (y - y')`.

The two terms of first order are bounded by `2 u a ≤ c u² + a² / c`, with a free `c > 0`. The
squares `(τ x' + M y')²` and `(P y' + M x')²` are again combinations of `x'²`, `y'²`, `x' y'`,
so after the sum over the nodes the right side is a combination of the three node sums of the
second values, plus `1 / c + τ + |M|` times the square of the distance of the velocity values
and `1 / c + P + |M|` times that of the pressure values. Nothing is divided by `τ`. A series is
within the `ℓ¹` distance of the rows of a second series, at every `θ`.

## Main results

* `polar_point` (scope: all real numbers, `c > 0`): the inequality at one node, from PDEAtlas'
  `two_mul_le_mul_sq_add_div`.
* `polar_sum_le` (scope: all finite families of nodes and components, all weights `w ≥ 0` of
  total mass at most `1`, all node values, `τ ≥ 0`, `P ≥ 0`, `c > 0`): the inequality for the
  three weighted sums.
* `abs_laurentEval_sub_le_sum` (scope: all rows, both kinds): two series differ by at most the
  `ℓ¹` distance of their rows.
* `velRowNodeVal`, `pressRowNodeVal`, `velNodeForm`, `pressNodeForm`, `mixNodeForm`: the node
  values of the series of arbitrary rows and their three node sums.
* `polar_row_le` (scope: all profiles, all even fields of nonzero scale, all tables of the
  class, all mesh rows, all second rows, `P ≥ 2K + 2L + 1`): `τ V + P G + 2 M C` of the exact
  rows at `β_i` is at most the combination of the three node sums of arbitrary second rows with
  the coefficients `τ + c (τ² + M²)`, `P + c (P² + M²)`, `2 M + 2 c M (τ + P)`, plus
  `(1 / c + τ + |M|) 3 ex² + (1 / c + P + |M|) 3 ey²`, for `ℓ¹` distances `ex`, `ey` of the
  rows.

## Relations

`sum_theta_evVelNodeVal_sq`, `sum_theta_evPressNodeVal_sq`,
`sum_theta_evVelNodeVal_mul_evPressNodeVal` (`OperatorRowForms.lean`) give the three forms of
the exact rows as node sums; `evVelNodeVal_eq_laurentEval`, `evPressNodeVal_zero_eq`,
`evPressNodeVal_one_eq`, `evPressNodeVal_two_eq` (`OperatorRows.lean`) the node values as
series; `abs_laurentCos_sub_le'`, `abs_laurentSin_sub_le'` (PDEAtlas, `TrigLaurentParts.lean`)
the distance of two series; SymLean's `quarterSinWeight_pos`, `sum_quarterSinWeight`
(`CosineQuadrature.lean`) the weights. The first three lemmas are general and are candidates
for PDEAtlas.

## What stays open

The right side has the node sums of the series of the second rows, not their moment forms
(`laurentGram`). For rows with the symmetry and the parity of the exact rows the two are equal
(`sum_quarterSinWeight_mul_laurentEval`); for the integer rows of a program neither is proved,
and without the parity the two differ to first order. The comparison of the node sums of the
rows of the program with the integers of the program is not in this module.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact.InverseResidual

open PDE.Analysis Finset CAS.Analysis
open NavierStokes.SpectralProfile (CandidateCoefficients)
open NavierStokes.Nonuniqueness.FiniteRank (DecayingCoefficients)
open NavierStokes.Nonuniqueness.FiniteRank.OddCoefficients (laurentEval)
open NavierStokes.Nonuniqueness.Determinant (betaNode thetaNode)
open NavierStokes.Nonuniqueness.EvenResidual

/-! ### One node -/

/-- **The split form at one node around second values.** For all real `τ`, `P`, `M`, all
`c > 0` and all values `x`, `y`, `x'`, `y'`: `τ x² + P y² + 2 M x y` is at most
`τ x'² + P y'² + 2 M x' y'` plus `c ((τ x' + M y')² + (P y' + M x')²)` plus
`(1 / c + τ + |M|) (x - x')² + (1 / c + P + |M|) (y - y')²`. -/
theorem polar_point {τ P M c : ℝ} (hc : 0 < c) (x y x' y' : ℝ) :
    τ * x ^ 2 + P * y ^ 2 + 2 * M * (x * y) ≤
      τ * x' ^ 2 + P * y' ^ 2 + 2 * M * (x' * y') +
        c * ((τ * x' + M * y') ^ 2 + (P * y' + M * x') ^ 2) +
        ((1 / c + τ + |M|) * (x - x') ^ 2 + (1 / c + P + |M|) * (y - y') ^ 2) := by
  have h1 := PDE.Analysis.two_mul_le_mul_sq_add_div hc (τ * x' + M * y') (x - x')
  have h2 := PDE.Analysis.two_mul_le_mul_sq_add_div hc (P * y' + M * x') (y - y')
  have p1 : 0 ≤ (|M| + M) * ((x - x') - (y - y')) ^ 2 :=
    mul_nonneg (by linarith [neg_abs_le M]) (sq_nonneg _)
  have p2 : 0 ≤ (|M| - M) * ((x - x') + (y - y')) ^ 2 :=
    mul_nonneg (by linarith [le_abs_self M]) (sq_nonneg _)
  have e : (1 / c + τ + |M|) * (x - x') ^ 2 + (1 / c + P + |M|) * (y - y') ^ 2 =
      (x - x') ^ 2 / c + (y - y') ^ 2 / c + τ * (x - x') ^ 2 + P * (y - y') ^ 2 +
        |M| * ((x - x') ^ 2 + (y - y') ^ 2) := by ring
  rw [e]
  linarith

/-! ### The sums over the nodes -/

/-- A sum over components and nodes of a combination of three families is the combination of
the three sums. -/
private theorem sum_sum_lin3 {ν κ : Type*} [Fintype ν] [Fintype κ] (w : ν → ℝ)
    (A B C : ν → κ → ℝ) (a b c : ℝ) :
    ∑ k, ∑ n, w n * (a * A n k + b * B n k + c * C n k) =
      a * ∑ k, ∑ n, w n * A n k + b * ∑ k, ∑ n, w n * B n k + c * ∑ k, ∑ n, w n * C n k := by
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun k _ ↦ sum_congr rfl fun n _ ↦ ?_
  ring

/-- **The split form of node values around second node values.** Let `w n ≥ 0` be weights of
total mass at most `1` on finitely many nodes, `τ ≥ 0`, `P ≥ 0`, `c > 0`, and let the node
values `x`, `y` be within `ex k`, `ey k` of second node values `x'`, `y'`, component by
component. Then `τ ∑ w x² + P ∑ w y² + 2 M ∑ w x y` is at most the combination of the three sums
of the second values with the coefficients `τ + c (τ² + M²)`, `P + c (P² + M²)` and
`2 M + c (2 τ M + 2 P M)`, plus `(1 / c + τ + |M|) ∑_k ex_k² + (1 / c + P + |M|) ∑_k ey_k²`.
The combination is `τ V' + P G' + 2 M C' + c (N₁ + N₂)` with `N₁ = τ² V' + 2 τ M C' + M² G'` and
`N₂ = P² G' + 2 P M C' + M² V'`. -/
theorem polar_sum_le {ν κ : Type*} [Fintype ν] [Fintype κ] {w : ν → ℝ}
    {x y x' y' : ν → κ → ℝ} {ex ey : κ → ℝ} {τ P M c : ℝ} (hw0 : ∀ n, 0 ≤ w n)
    (hw1 : ∑ n, w n ≤ 1) (hτ : 0 ≤ τ) (hP : 0 ≤ P) (hc : 0 < c)
    (hx : ∀ n k, |x n k - x' n k| ≤ ex k) (hy : ∀ n k, |y n k - y' n k| ≤ ey k) :
    τ * ∑ k, ∑ n, w n * (x n k * x n k) + P * ∑ k, ∑ n, w n * (y n k * y n k) +
        2 * M * ∑ k, ∑ n, w n * (x n k * y n k) ≤
      (τ + c * (τ ^ 2 + M ^ 2)) * ∑ k, ∑ n, w n * (x' n k * x' n k) +
        (P + c * (P ^ 2 + M ^ 2)) * ∑ k, ∑ n, w n * (y' n k * y' n k) +
        (2 * M + c * (2 * τ * M + 2 * P * M)) * ∑ k, ∑ n, w n * (x' n k * y' n k) +
        ((1 / c + τ + |M|) * ∑ k, ex k ^ 2 + (1 / c + P + |M|) * ∑ k, ey k ^ 2) := by
  have hcx : 0 ≤ 1 / c + τ + |M| := by positivity
  have hcy : 0 ≤ 1 / c + P + |M| := by positivity
  -- one node, one component
  have hpt : ∀ n k, τ * (x n k * x n k) + P * (y n k * y n k) + 2 * M * (x n k * y n k) ≤
      (τ + c * (τ ^ 2 + M ^ 2)) * (x' n k * x' n k) +
        (P + c * (P ^ 2 + M ^ 2)) * (y' n k * y' n k) +
        (2 * M + c * (2 * τ * M + 2 * P * M)) * (x' n k * y' n k) +
        ((1 / c + τ + |M|) * ex k ^ 2 + (1 / c + P + |M|) * ey k ^ 2) := by
    intro n k
    have h := polar_point (τ := τ) (P := P) (M := M) hc (x n k) (y n k) (x' n k) (y' n k)
    have h1 : (x n k - x' n k) ^ 2 ≤ ex k ^ 2 :=
      sq_le_sq' (abs_le.mp (hx n k)).1 (abs_le.mp (hx n k)).2
    have h2 : (y n k - y' n k) ^ 2 ≤ ey k ^ 2 :=
      sq_le_sq' (abs_le.mp (hy n k)).1 (abs_le.mp (hy n k)).2
    have h3 := mul_le_mul_of_nonneg_left h1 hcx
    have h4 := mul_le_mul_of_nonneg_left h2 hcy
    linarith
  -- the sum over the nodes of one component
  have hk : ∀ k,
      ∑ n, w n * (τ * (x n k * x n k) + P * (y n k * y n k) + 2 * M * (x n k * y n k)) ≤
        ∑ n, w n * ((τ + c * (τ ^ 2 + M ^ 2)) * (x' n k * x' n k) +
            (P + c * (P ^ 2 + M ^ 2)) * (y' n k * y' n k) +
            (2 * M + c * (2 * τ * M + 2 * P * M)) * (x' n k * y' n k)) +
          ((1 / c + τ + |M|) * ex k ^ 2 + (1 / c + P + |M|) * ey k ^ 2) := by
    intro k
    have hE : 0 ≤ (1 / c + τ + |M|) * ex k ^ 2 + (1 / c + P + |M|) * ey k ^ 2 := by positivity
    have h1 :
        ∑ n, w n * (τ * (x n k * x n k) + P * (y n k * y n k) + 2 * M * (x n k * y n k)) ≤
          ∑ n, (w n * ((τ + c * (τ ^ 2 + M ^ 2)) * (x' n k * x' n k) +
              (P + c * (P ^ 2 + M ^ 2)) * (y' n k * y' n k) +
              (2 * M + c * (2 * τ * M + 2 * P * M)) * (x' n k * y' n k)) +
            w n * ((1 / c + τ + |M|) * ex k ^ 2 + (1 / c + P + |M|) * ey k ^ 2)) :=
      sum_le_sum fun n _ ↦ by
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (hpt n k) (hw0 n)
    rw [sum_add_distrib, ← sum_mul] at h1
    have h2 := mul_le_of_le_one_left hE hw1
    linarith
  -- the sum over the components, and the three sums of each side
  have hsum := sum_le_sum fun k (_ : k ∈ (univ : Finset κ)) ↦ hk k
  have eL :
      ∑ k, ∑ n, w n * (τ * (x n k * x n k) + P * (y n k * y n k) + 2 * M * (x n k * y n k)) =
        τ * ∑ k, ∑ n, w n * (x n k * x n k) + P * ∑ k, ∑ n, w n * (y n k * y n k) +
          2 * M * ∑ k, ∑ n, w n * (x n k * y n k) :=
    sum_sum_lin3 w (fun n k ↦ x n k * x n k) (fun n k ↦ y n k * y n k)
      (fun n k ↦ x n k * y n k) τ P (2 * M)
  have eR :
      ∑ k, (∑ n, w n * ((τ + c * (τ ^ 2 + M ^ 2)) * (x' n k * x' n k) +
            (P + c * (P ^ 2 + M ^ 2)) * (y' n k * y' n k) +
            (2 * M + c * (2 * τ * M + 2 * P * M)) * (x' n k * y' n k)) +
          ((1 / c + τ + |M|) * ex k ^ 2 + (1 / c + P + |M|) * ey k ^ 2)) =
        (τ + c * (τ ^ 2 + M ^ 2)) * ∑ k, ∑ n, w n * (x' n k * x' n k) +
          (P + c * (P ^ 2 + M ^ 2)) * ∑ k, ∑ n, w n * (y' n k * y' n k) +
          (2 * M + c * (2 * τ * M + 2 * P * M)) * ∑ k, ∑ n, w n * (x' n k * y' n k) +
          ((1 / c + τ + |M|) * ∑ k, ex k ^ 2 + (1 / c + P + |M|) * ∑ k, ey k ^ 2) := by
    rw [sum_add_distrib, sum_sum_lin3 w (fun n k ↦ x' n k * x' n k) (fun n k ↦ y' n k * y' n k)
      (fun n k ↦ x' n k * y' n k), sum_add_distrib, ← mul_sum, ← mul_sum]
  exact (eL.symm.le.trans hsum).trans eR.le

/-! ### Series of arbitrary rows at the nodes of the sine rule -/

/-- Two series of one kind on the window `T` differ at every `θ` by at most the `ℓ¹` distance
of their rows. -/
theorem abs_laurentEval_sub_le_sum (isCos : Bool) (T : ℕ) (φ ψ : ℕ → ℝ) (θ : ℝ) :
    |laurentEval isCos T φ θ - laurentEval isCos T ψ θ| ≤
      ∑ i ∈ range (2 * T + 1), |φ i - ψ i| := by
  cases isCos
  · exact abs_laurentSin_sub_le' T φ ψ θ
  · exact abs_laurentCos_sub_le' T φ ψ θ

/-- The node values of the three velocity series of arbitrary rows `x k` on the window
`2L + 2K + 1`: a cosine series for `k = 0`, sine series for `k = 1, 2`, at the node `θ_n` of
the rule with `P + 1` nodes. -/
def velRowNodeVal (L K P : ℕ) (x : Fin 3 → ℕ → ℝ) (n : Fin (P + 1)) (k : Fin 3) : ℝ :=
  laurentEval (evIsCos k) (2 * L + 2 * K + 1) (x k) (thetaNode P n)

/-- The node values of the pressure series of arbitrary rows `y0`, `y1` on the window `2L`: the
cosine series of `y0`, the sine series of `y1`, and `0` for the azimuthal component. -/
def pressRowNodeVal (L P : ℕ) (y0 y1 : ℕ → ℝ) (n : Fin (P + 1)) : Fin 3 → ℝ
  | 0 => laurentCos (2 * L) y0 (thetaNode P n)
  | 1 => laurentSin (2 * L) y1 (thetaNode P n)
  | 2 => 0

/-- The radial pressure node value of arbitrary rows is the cosine series of `y0`. -/
theorem pressRowNodeVal_zero (L P : ℕ) (y0 y1 : ℕ → ℝ) (n : Fin (P + 1)) :
    pressRowNodeVal L P y0 y1 n 0 = laurentCos (2 * L) y0 (thetaNode P n) := rfl

/-- The polar pressure node value of arbitrary rows is the sine series of `y1`. -/
theorem pressRowNodeVal_one (L P : ℕ) (y0 y1 : ℕ → ℝ) (n : Fin (P + 1)) :
    pressRowNodeVal L P y0 y1 n 1 = laurentSin (2 * L) y1 (thetaNode P n) := rfl

/-- The azimuthal pressure node value of arbitrary rows is zero. -/
theorem pressRowNodeVal_two (L P : ℕ) (y0 y1 : ℕ → ℝ) (n : Fin (P + 1)) :
    pressRowNodeVal L P y0 y1 n 2 = 0 := rfl

/-- The node sum `∑_k ∑_n w_n X_k (θ_n)²` of the velocity series of arbitrary rows. -/
def velNodeForm (L K P : ℕ) (x : Fin 3 → ℕ → ℝ) : ℝ :=
  ∑ k : Fin 3, ∑ n : Fin (P + 1),
    quarterSinWeight P n * (velRowNodeVal L K P x n k * velRowNodeVal L K P x n k)

/-- The node sum `∑_k ∑_n w_n Y_k (θ_n)²` of the pressure series of arbitrary rows. -/
def pressNodeForm (L P : ℕ) (y0 y1 : ℕ → ℝ) : ℝ :=
  ∑ k : Fin 3, ∑ n : Fin (P + 1),
    quarterSinWeight P n * (pressRowNodeVal L P y0 y1 n k * pressRowNodeVal L P y0 y1 n k)

/-- The node sum `∑_k ∑_n w_n X_k (θ_n) Y_k (θ_n)` of the velocity and the pressure series of
arbitrary rows. -/
def mixNodeForm (L K P : ℕ) (x : Fin 3 → ℕ → ℝ) (y0 y1 : ℕ → ℝ) : ℝ :=
  ∑ k : Fin 3, ∑ n : Fin (P + 1),
    quarterSinWeight P n * (velRowNodeVal L K P x n k * pressRowNodeVal L P y0 y1 n k)

/-! ### One mesh row of a field -/

section Row

variable {M L N K : ℕ} (B : DecayingCoefficients M L) (A : CandidateCoefficients N K)
  {p : Fin 3 → TrigPoly2 (2 * N + 2 * M + 6) (2 * K + 2 * L + 1) ℝ}
  {pr : Fin 3 → ℝ → ℕ → ℝ}

/-- **The split form of a mesh row around arbitrary second rows.** For a field with a nonzero
scale, a table `p` with the rows `pr`, `P ≥ 2K + 2L + 1`, a mesh row `β_i`, weights `τ ≥ 0`,
`Pw ≥ 0`, any `Mw`, and `c > 0`: if second rows `x' k`, `y0'`, `y1'` are within `ex`, `ey` of
the velocity rows and of the two pressure rows at `β_i` in the `ℓ¹` distance on their windows,
then `τ V + Pw G + 2 Mw C` of the exact rows is at most the combination of the three node sums
of the second rows with the coefficients `τ + c (τ² + Mw²)`, `Pw + c (Pw² + Mw²)`,
`2 Mw + c (2 τ Mw + 2 Pw Mw)`, plus `(1 / c + τ + |Mw|) 3 ex² + (1 / c + Pw + |Mw|) 3 ey²`. -/
theorem polar_row_le (hs : B.scale ≠ 0) (hp : TableRows p pr) {P : ℕ}
    (hLP : 2 * K + 2 * L + 1 ≤ P) (Nn : ℕ) (i : Fin (Nn + 1)) {τ Pw Mw c ex ey : ℝ}
    (hτ : 0 ≤ τ) (hPw : 0 ≤ Pw) (hc : 0 < c) (x' : Fin 3 → ℕ → ℝ) (y0' y1' : ℕ → ℝ)
    (hx : ∀ k, ∑ q ∈ range (2 * (2 * L + 2 * K + 1) + 1),
      |evVelRow B A pr k (betaNode Nn i) q - x' k q| ≤ ex)
    (hy0 : ∑ q ∈ range (2 * (2 * L) + 1), |evPressRow0 B (betaNode Nn i) q - y0' q| ≤ ey)
    (hy1 : ∑ q ∈ range (2 * (2 * L) + 1), |evPressRow1 B (betaNode Nn i) q - y1' q| ≤ ey) :
    τ * velRowForm B A pr (betaNode Nn i) + Pw * pressRowForm B (betaNode Nn i) +
        2 * Mw * mixRowForm B A pr (betaNode Nn i) ≤
      (τ + c * (τ ^ 2 + Mw ^ 2)) * velNodeForm L K P x' +
        (Pw + c * (Pw ^ 2 + Mw ^ 2)) * pressNodeForm L P y0' y1' +
        (2 * Mw + c * (2 * τ * Mw + 2 * Pw * Mw)) * mixNodeForm L K P x' y0' y1' +
        ((1 / c + τ + |Mw|) * (3 * ex ^ 2) + (1 / c + Pw + |Mw|) * (3 * ey ^ 2)) := by
  have hP0 : 0 < P := by omega
  have hL2 : 2 * L ≤ P := by omega
  have hey : 0 ≤ ey := (sum_nonneg fun _ _ ↦ abs_nonneg _).trans hy0
  -- the node values of the exact rows are within the distances of the second node values
  have hxd : ∀ (n : Fin (P + 1)) (k : Fin 3),
      |evVelNodeVal B A p Nn P n i k - velRowNodeVal L K P x' n k| ≤ ex := fun n k ↦ by
    rw [evVelNodeVal_eq_laurentEval B A hs hp Nn P n i k]
    exact (abs_laurentEval_sub_le_sum _ _ _ _ _).trans (hx k)
  have hy0d : ∀ n : Fin (P + 1),
      |evPressNodeVal B Nn P n i 0 - pressRowNodeVal L P y0' y1' n 0| ≤ ey := fun n ↦ by
    rw [evPressNodeVal_zero_eq, pressRowNodeVal_zero]
    exact (abs_laurentCos_sub_le' _ _ _ _).trans hy0
  have hy1d : ∀ n : Fin (P + 1),
      |evPressNodeVal B Nn P n i 1 - pressRowNodeVal L P y0' y1' n 1| ≤ ey := fun n ↦ by
    rw [evPressNodeVal_one_eq, pressRowNodeVal_one]
    exact (abs_laurentSin_sub_le' _ _ _ _).trans hy1
  have hy2d : ∀ n : Fin (P + 1),
      |evPressNodeVal B Nn P n i 2 - pressRowNodeVal L P y0' y1' n 2| ≤ ey := fun n ↦ by
    rw [evPressNodeVal_two_eq, pressRowNodeVal_two, sub_zero, abs_zero]
    exact hey
  have hyd : ∀ (n : Fin (P + 1)) (k : Fin 3),
      |evPressNodeVal B Nn P n i k - pressRowNodeVal L P y0' y1' n k| ≤ ey := fun n k ↦ by
    fin_cases k
    · exact hy0d n
    · exact hy1d n
    · exact hy2d n
  have e3x : 3 * ex ^ 2 = ∑ _k : Fin 3, ex ^ 2 := by
    rw [Fin.sum_univ_three]
    ring
  have e3y : 3 * ey ^ 2 = ∑ _k : Fin 3, ey ^ 2 := by
    rw [Fin.sum_univ_three]
    ring
  rw [← sum_theta_evVelNodeVal_sq B A hs hp hLP Nn i,
    ← sum_theta_evPressNodeVal_sq B hP0 hL2 Nn i,
    ← sum_theta_evVelNodeVal_mul_evPressNodeVal B A hs hp hLP Nn i, e3x, e3y]
  exact polar_sum_le (w := fun n : Fin (P + 1) ↦ quarterSinWeight P n)
    (x := fun n k ↦ evVelNodeVal B A p Nn P n i k)
    (y := fun n k ↦ evPressNodeVal B Nn P n i k) (x' := velRowNodeVal L K P x')
    (y' := pressRowNodeVal L P y0' y1') (ex := fun _ ↦ ex) (ey := fun _ ↦ ey)
    (fun n ↦ (quarterSinWeight_pos hP0 n).le) (sum_quarterSinWeight hP0).le hτ hPw hc hxd hyd

end Row

end NavierStokes.Nonuniqueness.Exact.InverseResidual
