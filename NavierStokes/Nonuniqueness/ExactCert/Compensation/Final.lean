/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Compensation.Setups
public import NavierStokes.Nonuniqueness.ExactCert.Compensation.Hints
public import NavierStokes.Nonuniqueness.Exact.Compensation.Fluid
import FloatLib.Tactic.Interval

/-!
# (4.70) and (4.72) for the November data, from the tests of the bands

## Motivation

Hou, Wang and Yang state `Q ⪰ 0` and `‖λ_max(Q)‖_{L∞} ≤ 4.47` for their compensation matrix
((4.70) and (4.72) of arXiv:2509.25116v3, p. 42) and certify them by Section 7.4. Which finite
list of kernel tests on the stored words of `approx_Q.mat` proves the two statements?

## The idea

"To verify `Q ⪰ 0`, we factor `Q(s, θ) = cos(π s / 2) Q̂(s, θ)`" (p. 68). Vertex tests of `Q`
itself cannot prove `Q ⪰ 0` in the cells that touch `ρ = 32`: there `Q = 0`, so the smallest
eigenvalue at those vertices is `0`, and the estimate gives `0` less a positive allowance. For
`Q̂` the lower tests of the band at `ρ = 32` have a positive threshold. The quarter square of
the radial variable and the polar angle is cut into `32` radial bands. For `Q̂` the list is: the
tests of the second derivatives on the `65` sample lines of every band, and the lower tests on
the lines of the grid of every band (`HatSecondChecks`, `HatLowerChecks`). For `Q` it is the same
with upper tests and the bound `4.47` (`QSecondChecks`, `QUpperChecks`). The hints of the bands
close by an inequality between natural numbers that the kernel decides here, with
`π² ≤ 9.8696066`. For `Q̂`: the threshold of a band, less three errors of a value and the
interpolation allowance, is at least `0`. For `Q`: the threshold of a band, plus three errors
of a value and the interpolation allowance, is at most `4.47`.

This is the estimate of Section 7.4 of the paper, with its factorization for (4.70), and with
three choices of ours. The grid is not uniform: every band has its own steps. The Frobenius
norms of the second derivatives are bounded on each band by their samples on the band plus
`κ = 0.053` times their global bound, which is the cell estimate (7.1) with Bernstein's
inequality, where the paper uses one global bound from (7.2). The test at a node is
Sylvester's criterion on integers with one threshold for the band, where the paper bounds the
eigenvalues at the nodes. The statements that come out are the printed ones.

## Main results

All for one example, the November `Q`.

* `margin_lower`, `margin_upper` (all hints): the inequality between natural numbers that
  closes a band.
* `hat_margin`, `q_margin`, `hat_global`, `q_global`, `hat_grid`, `q_grid`: the hints of the
  `32` bands satisfy these inequalities (decided by the kernel).
* `HatSecondChecks`, `HatLowerChecks`, `QSecondChecks`, `QUpperChecks`: the four lists of tests,
  as propositions.
* `hat_nonneg_of_checks`, `q_le_of_checks`: `Q̂ ⪰ 0` and `λ_max(Q) ≤ 4.47` on the quarter square,
  from the lists.
* `compensation_nonneg_of_checks`: (4.70) from `HatSecondChecks` and `HatLowerChecks`.
* `compensation_le_of_checks`: (4.72) from `QSecondChecks` and `QUpperChecks`.

## Relations

`Compensation.bandSamples_of_checks`, `exists_band_of_certificate`
(`Exact/Compensation/Certificate.lean`), `Expansion.inner_operator_nonneg`, `inner_operator_le`,
`November.compensation_equatorSigns` (`Exact/Compensation/Fluid.lean`),
`Expansion.dotProduct_normalizedMatrix_nonneg_of_hat`. The statements `CompensationNonneg`,
`CompensationLe` are those of `Exact/Ball/NovemberSetting.lean`. `Instance.lean` supplies the four
lists of tests from the modules of the bands and states (4.70), (4.72) and the two bounds of `K₅`
without hypotheses.

## What stays open

The four lists are hypotheses here. They are `2 · 32 · 65` tests of sample lines and `2305`
tests of lines of the grids, in `128` modules of this folder.
-/

@[expose] public section

open CAS.Numerics Finset Matrix Set
open NavierStokes.SpectralProfile NavierStokes.Nonuniqueness.Exact.Compensation
open scoped RealInnerProductSpace

namespace NavierStokes.Nonuniqueness.Exact.November.Bands

/-! ### The allowance of a band -/

/-- `π² ≤ 9.8696066`. -/
theorem pi_sq_le : Real.pi ^ 2 ≤ 98696066 / 10 ^ 7 := by interval

/-- **The interpolation allowance of a band is at most `Y / 2²⁰⁸`**, when
`9.8696066 · X ≤ K · Y` for the numbers `X = (1000 D₀ + 53 G₀) (2 nθ)² + (1000 D₁ + 53 G₁) (64 n)²`
and `K = 8000 (64 n)² (2 nθ)²` of the band: the allowance is `π² X / (K · 2²⁰⁸)`. -/
theorem allowance_le {D₀ D₁ G₀ G₁ n nθ : ℕ} (hn : 0 < n) (hnθ : 0 < nθ) {Y : ℝ}
    (h : 98696066 * ((1000 * (D₀ : ℝ) + 53 * G₀) * (2 * nθ) ^ 2 +
      (1000 * (D₁ : ℝ) + 53 * G₁) * (64 * n) ^ 2) ≤
        8 * 1000 * 10 ^ 7 * (64 * (n : ℝ)) ^ 2 * (2 * nθ) ^ 2 * Y) :
    (((D₀ : ℝ) / 2 ^ 208 + 53 / 1000 * (G₀ / 2 ^ 208)) *
        (((64 : ℕ) : ℝ) * (((4 : ℕ) : ℝ) * Real.pi / (2 * ((8192 : ℕ) : ℝ))) / n) ^ 2 +
      ((D₁ : ℝ) / 2 ^ 208 + 53 / 1000 * (G₁ / 2 ^ 208)) * (Real.pi / 2 / nθ) ^ 2) / 8 ≤
      Y / 2 ^ 208 := by
  have hn' : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have hnθ' : (nθ : ℝ) ≠ 0 := (Nat.cast_pos.mpr hnθ).ne'
  have hX0 : (0 : ℝ) ≤ (1000 * (D₀ : ℝ) + 53 * G₀) * (2 * nθ) ^ 2 +
      (1000 * (D₁ : ℝ) + 53 * G₁) * (64 * n) ^ 2 := by positivity
  have hK0 : (0 : ℝ) < 8 * 1000 * (64 * (n : ℝ)) ^ 2 * (2 * nθ) ^ 2 := by positivity
  have hA : (((D₀ : ℝ) / 2 ^ 208 + 53 / 1000 * (G₀ / 2 ^ 208)) *
        (((64 : ℕ) : ℝ) * (((4 : ℕ) : ℝ) * Real.pi / (2 * ((8192 : ℕ) : ℝ))) / n) ^ 2 +
      ((D₁ : ℝ) / 2 ^ 208 + 53 / 1000 * (G₁ / 2 ^ 208)) * (Real.pi / 2 / nθ) ^ 2) / 8 =
      Real.pi ^ 2 * ((1000 * (D₀ : ℝ) + 53 * G₀) * (2 * nθ) ^ 2 +
        (1000 * (D₁ : ℝ) + 53 * G₁) * (64 * n) ^ 2) /
          (8 * 1000 * (64 * (n : ℝ)) ^ 2 * (2 * nθ) ^ 2 * 2 ^ 208) := by
    push_cast
    field_simp
    ring
  have h1 := mul_le_mul_of_nonneg_right pi_sq_le hX0
  rw [hA, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [h1, h]

/-- **A band closes from below.** Let `E₃` be at least three errors `ε` of a value, in units
`2⁻²⁰⁸`. If the hints of a band satisfy the inequality between natural numbers
`9.8696066 · X + K · E₃ ≤ K · τ` (scaled by `10⁷`), the threshold less three errors and the
allowance of the band is nonnegative. -/
theorem margin_lower {τ D₀ D₁ G₀ G₁ n nθ E₃ : ℕ} {ε : ℝ} (hn : 0 < n) (hnθ : 0 < nθ)
    (hε : 3 * ε * 2 ^ 208 ≤ (E₃ : ℝ))
    (hc : 98696066 * ((1000 * D₀ + 53 * G₀) * (2 * nθ) ^ 2 +
        (1000 * D₁ + 53 * G₁) * (64 * n) ^ 2) +
      8 * 1000 * 10 ^ 7 * (64 * n) ^ 2 * (2 * nθ) ^ 2 * E₃ ≤
        8 * 1000 * 10 ^ 7 * (64 * n) ^ 2 * (2 * nθ) ^ 2 * τ) :
    (0 : ℝ) ≤ ((τ : ℝ) / 2 ^ 208 - 3 * ε) -
      (((D₀ : ℝ) / 2 ^ 208 + 53 / 1000 * (G₀ / 2 ^ 208)) *
          (((64 : ℕ) : ℝ) * (((4 : ℕ) : ℝ) * Real.pi / (2 * ((8192 : ℕ) : ℝ))) / n) ^ 2 +
        ((D₁ : ℝ) / 2 ^ 208 + 53 / 1000 * (G₁ / 2 ^ 208)) * (Real.pi / 2 / nθ) ^ 2) / 8 := by
  have hc' := (Nat.cast_le (α := ℝ)).mpr hc
  push_cast at hc'
  have hA := allowance_le (D₀ := D₀) (D₁ := D₁) (G₀ := G₀) (G₁ := G₁) hn hnθ
    (Y := (τ : ℝ) - E₃) (by linarith)
  have h2 : (0 : ℝ) < 2 ^ 208 := by positivity
  have h3 : ((τ : ℝ) - E₃) / 2 ^ 208 ≤ (τ : ℝ) / 2 ^ 208 - 3 * ε := by
    rw [sub_div, sub_le_sub_iff_left, le_div_iff₀ h2]
    exact hε
  linarith

/-- **A band closes from above.** Let `E₃` be at least three errors `ε` of a value, in units
`2⁻²⁰⁸`. If the hints of a band satisfy the inequality between natural numbers
`9.8696066 · X + K · (τ + E₃) ≤ K · M` (scaled by `10⁷`) and `M / 2²⁰⁸ ≤ m₀`, the threshold plus
three errors and the allowance of the band is at most `m₀`. -/
theorem margin_upper {τ D₀ D₁ G₀ G₁ n nθ E₃ M : ℕ} {ε m₀ : ℝ} (hn : 0 < n) (hnθ : 0 < nθ)
    (hε : 3 * ε * 2 ^ 208 ≤ (E₃ : ℝ)) (hM : (M : ℝ) / 2 ^ 208 ≤ m₀)
    (hc : 98696066 * ((1000 * D₀ + 53 * G₀) * (2 * nθ) ^ 2 +
        (1000 * D₁ + 53 * G₁) * (64 * n) ^ 2) +
      8 * 1000 * 10 ^ 7 * (64 * n) ^ 2 * (2 * nθ) ^ 2 * (τ + E₃) ≤
        8 * 1000 * 10 ^ 7 * (64 * n) ^ 2 * (2 * nθ) ^ 2 * M) :
    ((τ : ℝ) / 2 ^ 208 + 3 * ε) +
      (((D₀ : ℝ) / 2 ^ 208 + 53 / 1000 * (G₀ / 2 ^ 208)) *
          (((64 : ℕ) : ℝ) * (((4 : ℕ) : ℝ) * Real.pi / (2 * ((8192 : ℕ) : ℝ))) / n) ^ 2 +
        ((D₁ : ℝ) / 2 ^ 208 + 53 / 1000 * (G₁ / 2 ^ 208)) * (Real.pi / 2 / nθ) ^ 2) / 8 ≤ m₀ := by
  have hc' := (Nat.cast_le (α := ℝ)).mpr hc
  push_cast at hc'
  have hA := allowance_le (D₀ := D₀) (D₁ := D₁) (G₀ := G₀) (G₁ := G₁) hn hnθ
    (Y := (M : ℝ) - τ - E₃) (by linarith)
  have h2 : (0 : ℝ) < 2 ^ 208 := by positivity
  have h3 : 3 * ε ≤ (E₃ : ℝ) / 2 ^ 208 := by
    rw [le_div_iff₀ h2]
    exact hε
  have h4 : ((M : ℝ) - τ - E₃) / 2 ^ 208 = (M : ℝ) / 2 ^ 208 - τ / 2 ^ 208 - E₃ / 2 ^ 208 := by
    ring
  linarith

/-- The sample steps of the certificates: `κ = 53/1000` bounds `((600 h₀)² + (300 h₁)²) / 8` for
`h₀ = 4 π / 16384` and `h₁ = 8 π / 16384`. -/
theorem kappa_le :
    ((2 * ((300 : ℕ) : ℝ) * (((4 : ℕ) : ℝ) * Real.pi / (2 * ((8192 : ℕ) : ℝ)))) ^ 2 +
      (2 * ((150 : ℕ) : ℝ) * (((8 : ℕ) : ℝ) * Real.pi / (2 * ((8192 : ℕ) : ℝ)))) ^ 2) / 8 ≤
      (53 / 1000 : ℝ) := by
  push_cast
  interval

/-! ### The hints of `Q̂` -/

/-- The hints of `Q̂` close every band from below at `0`. -/
theorem hat_margin : ∀ b < 32,
    98696066 * ((1000 * hatD0 b + 53 * hatG0) * (2 * hatNθ b) ^ 2 +
        (1000 * hatD1 b + 53 * hatG1) * (64 * hatN b) ^ 2) +
      8 * 1000 * 10 ^ 7 * (64 * hatN b) ^ 2 * (2 * hatNθ b) ^ 2 * hatEps3 ≤
        8 * 1000 * 10 ^ 7 * (64 * hatN b) ^ 2 * (2 * hatNθ b) ^ 2 * hatTau b := by
  cega

/-- The sample bounds of every band of `Q̂` are at most `(1 - κ)` times the global bounds. -/
theorem hat_global : ∀ b < 32, hatD0 b * 1000 ≤ 947 * hatG0 ∧ hatD1 b * 1000 ≤ 947 * hatG1 := by
  cega

/-- The grids of the bands of `Q̂`: the radial cells divide the `256` mesh steps of a band, and
the angular cells are `1024`, `2048` or `4096`. -/
theorem hat_grid : ∀ b < 32, 0 < hatN b ∧ hatN b ∣ 64 * 4 ∧
    (hatNθ b = 1024 ∨ hatNθ b = 2048 ∨ hatNθ b = 4096) := by
  cega

/-- Three errors of a value of `Q̂` are at most `hatEps3` units. -/
theorem hat_eps : 3 * evalError (600 * ((12 : ℕ) : ℝ)) * 2 ^ 208 ≤ (hatEps3 : ℝ) := by
  rw [evalError, hatEps3]
  push_cast
  interval (precision := 120)

/-- The error radius of the values of `∂tt Q̂` covers their error. -/
theorem hat_eta0 :
    evalError (600 ^ 2 * (600 * ((12 : ℕ) : ℝ))) ≤ (hatEta0 : ℝ) / 2 ^ 208 := by
  rw [evalError, hatEta0]
  push_cast
  interval (precision := 120)

/-- The error radius of the values of `∂θθ Q̂` covers their error. -/
theorem hat_eta1 :
    evalError (300 ^ 2 * (600 * ((12 : ℕ) : ℝ))) ≤ (hatEta1 : ℝ) / 2 ^ 208 := by
  rw [evalError, hatEta1]
  push_cast
  interval (precision := 120)

/-- **The tests of the second derivatives of `Q̂`**: they pass on the `65` sample lines of each
of the `32` bands. -/
def HatSecondChecks : Prop :=
  ∀ b < 32, ∀ i ≤ 64,
    hat1025.lineSecond hatEta0 (hatD0 b) hatEta1 (hatD1 b) ((b * 64 + i) * 4) = true

/-- **The lower tests of `Q̂`**: they pass on the lines of the grid of each of the `32` bands. -/
def HatLowerChecks : Prop :=
  ∀ b < 32, ∀ i ≤ hatN b,
    (hatSetup (hatNθ b)).lineLower (hatTau b) (b * (64 * 4) + i * (64 * 4 / hatN b)) = true

/-- The mesh `8192` is the angular cells of a band times its stride. -/
theorem mesh_eq {nθ : ℕ} (h : nθ = 1024 ∨ nθ = 2048 ∨ nθ = 4096) : 8192 = nθ * (8192 / nθ) := by
  rcases h with rfl | rfl | rfl <;> rfl

/-- **`Q̂ ⪰ 0` on the quarter square, from the tests** (Hou, Wang and Yang, Section 7.4,
p. 68). -/
theorem hat_nonneg_of_checks (h₁ : HatSecondChecks) (h₂ : HatLowerChecks) {t θ : ℝ}
    (ht : t ∈ Icc 0 (Real.pi / 2)) (hθ : θ ∈ Icc 0 (Real.pi / 2)) (v : Fin 3 → ℝ) :
    0 ≤ v ⬝ᵥ compensation.hat.normalizedMatrix t θ *ᵥ v := by
  have hgrid := hat_grid
  choose! numv hnumv using fun b (hb : b < 32) ↦ (hatSetup_spec (hgrid b hb).2.2).2.2
  have hG₀ : ∀ b < 32, (hatD0 b : ℝ) ≤ (1 - 53 / 1000) * (hatG0 : ℝ) := fun b hb ↦ by
    have h' := (Nat.cast_le (α := ℝ)).mpr (hat_global b hb).1
    push_cast at h'
    linarith
  have hG₁ : ∀ b < 32, (hatD1 b : ℝ) ≤ (1 - 53 / 1000) * (hatG1 : ℝ) := fun b hb ↦ by
    have h' := (Nat.cast_le (α := ℝ)).mpr (hat_global b hb).2
    push_cast at h'
    linarith
  have hs := bandSamples_of_checks (E := compensation.hat) (N := 8192) (Bb := 32) (r := 64)
    (d := 4) (N₁ := 1024) (sd := 8) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (sound .cosEven true ang1025_eq)
    (evaluates_hat ang1025 1025) rfl hat_eta0 hat_eta1 h₁ kappa_le (by interval) hG₀ hG₁
  obtain ⟨b, hb, hlow, -⟩ := exists_band_of_certificate hs (by norm_num)
    (Sv := fun b ↦ hatSetup (hatNθ b)) (numv := numv) (n := hatN) (nθ := hatNθ)
    (sv := fun b ↦ 8192 / hatNθ b) (fun b hb ↦ (hgrid b hb).1) (fun b hb ↦ (hgrid b hb).2.1)
    (fun b hb ↦ mesh_eq (hgrid b hb).2.2) (fun b hb ↦ (hatSetup_spec (hgrid b hb).2.2).1) hnumv
    (fun b hb ↦ (hatSetup_spec (hgrid b hb).2.2).2.1) ht hθ v
  have key := hlow (hatTau b) 0 (margin_lower (hgrid b hb).1
    (by rcases (hgrid b hb).2.2 with h | h | h <;> rw [h] <;> norm_num) hat_eps
    (hat_margin b hb)) (h₂ b hb)
  rwa [zero_mul] at key

/-! ### The hints of `Q` -/

/-- The hints of `Q` close every band from above at `4.47`. -/
theorem q_margin : ∀ b < 32,
    98696066 * ((1000 * qD0 b + 53 * qG0) * (2 * qNθ b) ^ 2 +
        (1000 * qD1 b + 53 * qG1) * (64 * qN b) ^ 2) +
      8 * 1000 * 10 ^ 7 * (64 * qN b) ^ 2 * (2 * qNθ b) ^ 2 * (qTau b + qEps3) ≤
        8 * 1000 * 10 ^ 7 * (64 * qN b) ^ 2 * (2 * qNθ b) ^ 2 * (447 * 2 ^ 208 / 100) := by
  cega

/-- The sample bounds of every band of `Q` are at most `(1 - κ)` times the global bounds. -/
theorem q_global : ∀ b < 32, qD0 b * 1000 ≤ 947 * qG0 ∧ qD1 b * 1000 ≤ 947 * qG1 := by
  cega

/-- The grids of the bands of `Q`. -/
theorem q_grid : ∀ b < 32, 0 < qN b ∧ qN b ∣ 64 * 4 ∧
    (qNθ b = 1024 ∨ qNθ b = 2048 ∨ qNθ b = 4096) := by
  cega

/-- Three errors of a value of `Q` are at most `qEps3` units. -/
theorem q_eps : 3 * evalError ((12 : ℕ) : ℝ) * 2 ^ 208 ≤ (qEps3 : ℝ) := by
  rw [evalError, qEps3]
  push_cast
  interval (precision := 120)

/-- The error radius of the values of `∂tt Q` covers their error. -/
theorem q_eta0 : evalError (600 ^ 2 * ((12 : ℕ) : ℝ)) ≤ (qEta0 : ℝ) / 2 ^ 208 := by
  rw [evalError, qEta0]
  push_cast
  interval (precision := 120)

/-- The error radius of the values of `∂θθ Q` covers their error. -/
theorem q_eta1 : evalError (300 ^ 2 * ((12 : ℕ) : ℝ)) ≤ (qEta1 : ℝ) / 2 ^ 208 := by
  rw [evalError, qEta1]
  push_cast
  interval (precision := 120)

/-- **The tests of the second derivatives of `Q`**: they pass on the `65` sample lines of each
of the `32` bands. -/
def QSecondChecks : Prop :=
  ∀ b < 32, ∀ i ≤ 64, q1025.lineSecond qEta0 (qD0 b) qEta1 (qD1 b) ((b * 64 + i) * 4) = true

/-- **The upper tests of `Q`**: they pass on the lines of the grid of each of the `32` bands. -/
def QUpperChecks : Prop :=
  ∀ b < 32, ∀ i ≤ qN b,
    (qSetup (qNθ b)).lineUpper (qTau b) (b * (64 * 4) + i * (64 * 4 / qN b)) = true

/-- **`λ_max(Q) ≤ 4.47` on the quarter square, from the tests** (Hou, Wang and Yang,
Section 7.4, p. 67). -/
theorem q_le_of_checks (h₁ : QSecondChecks) (h₂ : QUpperChecks) {t θ : ℝ}
    (ht : t ∈ Icc 0 (Real.pi / 2)) (hθ : θ ∈ Icc 0 (Real.pi / 2)) (v : Fin 3 → ℝ) :
    v ⬝ᵥ compensation.normalizedMatrix t θ *ᵥ v ≤ 447 / 100 * (v ⬝ᵥ v) := by
  have hgrid := q_grid
  choose! numv hnumv using fun b (hb : b < 32) ↦ (qSetup_spec (hgrid b hb).2.2).2.2
  have hG₀ : ∀ b < 32, (qD0 b : ℝ) ≤ (1 - 53 / 1000) * (qG0 : ℝ) := fun b hb ↦ by
    have h' := (Nat.cast_le (α := ℝ)).mpr (q_global b hb).1
    push_cast at h'
    linarith
  have hG₁ : ∀ b < 32, (qD1 b : ℝ) ≤ (1 - 53 / 1000) * (qG1 : ℝ) := fun b hb ↦ by
    have h' := (Nat.cast_le (α := ℝ)).mpr (q_global b hb).2
    push_cast at h'
    linarith
  have hM : (((447 * 2 ^ 208 / 100 : ℕ) : ℝ)) / 2 ^ 208 ≤ 447 / 100 := by
    rw [div_le_iff₀ (by positivity)]
    refine (Nat.cast_div_le (m := 447 * 2 ^ 208) (n := 100)).trans (le_of_eq ?_)
    push_cast
    ring
  have hs := bandSamples_of_checks (E := compensation) (N := 8192) (Bb := 32) (r := 64)
    (d := 4) (N₁ := 1024) (sd := 8) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (sound .cosOdd false ang1025_eq)
    (evaluates_q ang1025 1025) rfl q_eta0 q_eta1 h₁ kappa_le (by interval) hG₀ hG₁
  obtain ⟨b, hb, -, hupp⟩ := exists_band_of_certificate hs (by norm_num)
    (Sv := fun b ↦ qSetup (qNθ b)) (numv := numv) (n := qN) (nθ := qNθ)
    (sv := fun b ↦ 8192 / qNθ b) (fun b hb ↦ (hgrid b hb).1) (fun b hb ↦ (hgrid b hb).2.1)
    (fun b hb ↦ mesh_eq (hgrid b hb).2.2) (fun b hb ↦ (qSetup_spec (hgrid b hb).2.2).1) hnumv
    (fun b hb ↦ (qSetup_spec (hgrid b hb).2.2).2.1) ht hθ v
  exact hupp (qTau b) (447 / 100) (margin_upper (hgrid b hb).1
    (by rcases (hgrid b hb).2.2 with h | h | h <;> rw [h] <;> norm_num) q_eps hM
    (q_margin b hb)) (h₂ b hb)

end Bands

/-- **(4.70) of Hou, Wang and Yang for the November data, from the tests of the bands**:
`Q ⪰ 0` at every point of `ℝ³` (arXiv:2509.25116v3, p. 42), if the tests of the second
derivatives and the lower tests of `Q̂ = Q / cos(π ρ / 64)` pass on all bands. The matrix `Q̂` is
positive semidefinite on the quarter square by the estimate of Section 7.4 on the bands, `Q` is
`cos t` times `Q̂`, and the reflection at the equator and the support in the ball carry the
statement to every point. -/
theorem compensation_nonneg_of_checks (h₁ : Bands.HatSecondChecks) (h₂ : Bands.HatLowerChecks) :
    CompensationNonneg :=
  fun x v ↦ compensation.inner_operator_nonneg radialDirichlet_compensation (by interval)
    compensation_equatorSigns
    (fun _ ht _ hθ y ↦ compensation.dotProduct_normalizedMatrix_nonneg_of_hat (fun _ ↦ rfl) ht
      (Bands.hat_nonneg_of_checks h₁ h₂ ht hθ y)) x v

/-- **(4.72) of Hou, Wang and Yang for the November data, from the tests of the bands**:
`⟪Q(x) v, v⟫ ≤ 4.47 |v|²` at every point of `ℝ³` (arXiv:2509.25116v3, p. 42), if the tests of
the second derivatives and the upper tests of `Q` pass on all bands. -/
theorem compensation_le_of_checks (h₁ : Bands.QSecondChecks) (h₂ : Bands.QUpperChecks) :
    CompensationLe :=
  fun x v ↦ compensation.inner_operator_le radialDirichlet_compensation (by interval)
    compensation_equatorSigns (by interval)
    (fun _ ht _ hθ y ↦ Bands.q_le_of_checks h₁ h₂ ht hθ y) x v

end NavierStokes.Nonuniqueness.Exact.November
