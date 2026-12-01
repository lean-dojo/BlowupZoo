/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.GramAmplitude
import NavierStokes.Nonuniqueness.Ball.QMatrix.Odd
import NavierStokes.Nonuniqueness.Ball.QMatrix.Even
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Derivative bounds of one row of a compensated combination against an angular function

Row `i` of the compensated frame coefficients `Q c` of a combination `ψ` of basis functions,
paired with a continuous function `Θ` of the polar angle with `|Θ| ≤ 1`, is the radial function
`F(r) = ∫₀^π (∑ⱼ Qᵢⱼ cⱼ)(r, θ) Θ(θ) sin θ`. By the separation of row `i` into radial factors
times angular factors (`sum_gramMatrix_mul_combinationFrame`), `F` is the finite sum of the
radial factors `uᵢₚ(r)` times the constant angular integrals `∫₀^π Sₐⱼ Θₙ Θ sin θ`
(`frameAngularPairing_eq_sum`), and is therefore smooth (`contDiff_frameAngularPairing`). The
Cauchy-Schwarz inequality and `∫₀^π Θ² sin θ ≤ 2` bound these integrals by `√2 ‖Sₐⱼ‖`
(`abs_frameAngularIntegral_le`).

With rates `(l + |α|) / 32` of the basis functions at most `ρ` and coefficient budgets
`∑ₙ |qₛₘₙ| ≤ qₘ`, every derivative of `F` is bounded on `[0, 32]` by
`√2 A ∑ₘ qₘ (ρ + (2m + 2) π / 64) ^ k` with the amplitude `A` of the combination
(`iteratedDerivBoundOn_frameAngularPairing`).

For the published compensation and `ρ = 25 / 4` this is the bound
`√2 A ∑ₘ qₘ (25 / 4 + (2m + 2) π / 64) ^ k`
(`iteratedDerivBoundOn_frameAngularPairing_published`). For the approximate eigenfunctions the
amplitudes are at most `2000` (odd) and `20000` (even), which gives the bounds with `A = 2000`
and `A = 20000` (`iteratedDerivBoundOn_oddFrameAngularPairing`,
`iteratedDerivBoundOn_evenFrameAngularPairing`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Ball

open MeasureTheory Set Real Finset
open PDE.Analysis PDE.Fluid.Stokes.Ball NavierStokes.SpectralProfile
open scoped ContDiff

variable {ι : Type*} [Fintype ι]

/-! ### Separation and smoothness -/

/-- The angular integral `∫₀^π Sₐⱼ Θₙ Θ sin θ` of the term `p = (m, j, a, n)` of row `i` against
a function `Θ` of the polar angle. -/
def frameAngularIntegral {M L : ℕ} (k : ι → ModeKind) (l : ι → ℕ) (i : Fin 3)
    (p : Fin M × Fin 3 × ι × Fin L) (Θ : ℝ → ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..π, gramAngularTerm k l i p θ * Θ θ * sin θ

/-- **Separation of the angular pairing.** Row `i` of `Q c` paired with `Θ` is the finite sum of
the radial factors of the terms times their angular integrals against `Θ`. -/
theorem frameAngularPairing_eq_sum {M L : ℕ} (Q : CompensationCoefficients M L)
    (k : ι → ModeKind) (l : ι → ℕ) (α w : ι → ℝ) (i : Fin 3) {Θ : ℝ → ℝ} (hΘ : Continuous Θ)
    (r : ℝ) :
    ∫ θ in (0 : ℝ)..π,
      (∑ j, gramMatrix Q r θ i j * combinationFrame k l α w r θ j) * Θ θ * sin θ =
      ∑ p : Fin M × Fin 3 × ι × Fin L,
        gramRadialTerm Q k l α w i p r * frameAngularIntegral k l i p Θ := by
  have hpt (θ : ℝ) :
      (∑ j, gramMatrix Q r θ i j * combinationFrame k l α w r θ j) * Θ θ * sin θ =
        ∑ p : Fin M × Fin 3 × ι × Fin L,
          gramRadialTerm Q k l α w i p r * (gramAngularTerm k l i p θ * Θ θ * sin θ) := by
    rw [sum_gramMatrix_mul_combinationFrame, Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun p _ ↦ by ring
  have hc (p : Fin M × Fin 3 × ι × Fin L) : Continuous fun θ ↦
      gramRadialTerm Q k l α w i p r * (gramAngularTerm k l i p θ * Θ θ * sin θ) :=
    (((continuous_gramAngularTerm k l i p).mul hΘ).mul continuous_sin).const_mul _
  simp only [hpt]
  rw [intervalIntegral.integral_finsetSum fun p _ ↦ (hc p).intervalIntegrable _ _]
  exact Finset.sum_congr rfl fun p _ ↦ intervalIntegral.integral_const_mul _ _

/-- **Smoothness.** Row `i` of `Q c` paired with a continuous `Θ` is smooth in `r` on the whole
line. -/
theorem contDiff_frameAngularPairing {M L : ℕ} (Q : CompensationCoefficients M L)
    (k : ι → ModeKind) (l : ι → ℕ) (α w : ι → ℝ) (i : Fin 3) {Θ : ℝ → ℝ}
    (hΘ : Continuous Θ) :
    ContDiff ℝ ∞ fun r ↦ ∫ θ in (0 : ℝ)..π,
      (∑ j, gramMatrix Q r θ i j * combinationFrame k l α w r θ j) * Θ θ * sin θ := by
  rw [show (fun r ↦ ∫ θ in (0 : ℝ)..π,
      (∑ j, gramMatrix Q r θ i j * combinationFrame k l α w r θ j) * Θ θ * sin θ) = _ from
    funext (frameAngularPairing_eq_sum Q k l α w i hΘ)]
  exact ContDiff.sum fun p _ ↦ (contDiff_gramRadialTerm Q k l α w i p).mul contDiff_const

/-! ### Bounds of the angular integrals -/

/-- For `|Θ| ≤ 1`, `∫₀^π Θ² sin θ ≤ ∫₀^π sin θ = 2`. -/
theorem integral_sq_mul_sin_le_two {Θ : ℝ → ℝ} (hΘ : Continuous Θ) (hΘ1 : ∀ θ, |Θ θ| ≤ 1) :
    ∫ θ in (0 : ℝ)..π, Θ θ ^ 2 * sin θ ≤ 2 := by
  have h2 : ∫ θ in (0 : ℝ)..π, sin θ = 2 := by
    rw [integral_sin, cos_zero, cos_pi]
    norm_num
  refine le_of_le_of_eq (intervalIntegral.integral_mono_on pi_pos.le
    (((hΘ.pow 2).mul continuous_sin).intervalIntegrable _ _)
    (continuous_sin.intervalIntegrable _ _) fun θ hθ ↦ ?_) h2
  have hs := sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2
  have hΘ2 : Θ θ ^ 2 ≤ 1 := by
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) (hΘ1 θ)
  nlinarith

omit [Fintype ι] in
/-- The angular integrals of the terms against `Θ` with `|Θ| ≤ 1` are at most `√2` times the
norms of the angular factors of the basis functions. -/
theorem abs_frameAngularIntegral_le {M L : ℕ} (k : ι → ModeKind) (l : ι → ℕ) (i : Fin 3)
    (p : Fin M × Fin 3 × ι × Fin L) {Θ : ℝ → ℝ} (hΘ : Continuous Θ) (hΘ1 : ∀ θ, |Θ θ| ≤ 1) :
    |frameAngularIntegral k l i p Θ| ≤ √(angularNormSq (k p.2.2.1) (l p.2.2.1) p.2.1) * √2 :=
  (abs_integral_mul_mul_sin_le (continuous_gramAngularTerm k l i p) hΘ).trans
    (mul_le_mul (Real.sqrt_le_sqrt (integral_gramAngularTerm_sq_le k l i p))
      (Real.sqrt_le_sqrt (integral_sq_mul_sin_le_two hΘ hΘ1)) (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _))

/-! ### Derivative bounds -/

/-- The collection of the bounds of the terms: weights whose sums over one radial mode are at
most `qₘ A` give `∑ₚ Xₚ Z_{m(p)} ≤ A ∑ₘ qₘ Zₘ` for `Z ≥ 0`. -/
theorem sum_mul_weight_le {M : ℕ} {T : Type*} [Fintype T] (X : Fin M × T → ℝ)
    (Z qw : Fin M → ℝ) {A : ℝ} (hZ : ∀ m, 0 ≤ Z m) (hA : ∀ m, ∑ t, X (m, t) ≤ qw m * A) :
    ∑ p, X p * Z p.1 ≤ A * ∑ m, qw m * Z m := by
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_le_sum fun m _ ↦ ?_
  calc ∑ t, X (m, t) * Z (m, t).1 = (∑ t, X (m, t)) * Z m := by rw [Finset.sum_mul]
    _ ≤ qw m * A * Z m := mul_le_mul_of_nonneg_right (hA m) (hZ m)
    _ = A * (qw m * Z m) := by ring

/-- **Derivative bounds of the angular pairing.** For a combination whose basis functions have
rates `(l + |α|) / 32` at most `ρ`, coefficient budgets `∑ₙ |qₛₘₙ| ≤ qₘ` of every stored entry
and a continuous `Θ` with `|Θ| ≤ 1`, every derivative of row `i` of `Q c` paired with `Θ` is
bounded on `[0, 32]` by `√2 A ∑ₘ qₘ (ρ + (2m + 2) π / 64) ^ k`, with the amplitude `A` of the
combination. -/
theorem iteratedDerivBoundOn_frameAngularPairing {M L : ℕ} (Q : CompensationCoefficients M L)
    (k : ι → ModeKind) (l : ι → ℕ) (α w : ι → ℝ) (i : Fin 3) {Θ : ℝ → ℝ}
    (hΘ : Continuous Θ) (hΘ1 : ∀ θ, |Θ θ| ≤ 1) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ : ∀ a, basisRadialRate 32 (l a) (α a) ≤ ρ) {qw : Fin M → ℝ}
    (hqw : ∀ s m, ∑ n, |Q.coefficient s m n| ≤ qw m) :
    IteratedDerivBoundOn (fun r ↦ ∫ θ in (0 : ℝ)..π,
      (∑ j, gramMatrix Q r θ i j * combinationFrame k l α w r θ j) * Θ θ * sin θ) (Icc 0 32)
      fun e ↦ √2 * gramAmplitude k l α w *
        ∑ m : Fin M, qw m * (ρ + (2 * (m : ℝ) + 2) * π / 64) ^ e := by
  have hterm (p : Fin M × Fin 3 × ι × Fin L) :
      IteratedDerivBoundOn
        (fun r ↦ gramRadialTerm Q k l α w i p r * frameAngularIntegral k l i p Θ) (Icc 0 32)
        fun e ↦ gramTermWeight Q k l α w i p *
          (√2 * (ρ + (2 * (p.1 : ℝ) + 2) * π / 64) ^ e) := by
    have hu := (iteratedDerivBoundOn_gramRadialTerm Q k l α w i p).const_mul
      (frameAngularIntegral k l i p Θ)
    refine (hu.congr (funext fun r ↦ mul_comm _ _)).mono fun e ↦ ?_
    have hJ := abs_frameAngularIntegral_le k l i p hΘ hΘ1
    have hr0 := basisRadialRate_nonneg (by norm_num : (0 : ℝ) < 32) (l p.2.2.1) (α p.2.2.1)
    have hm0 : (0 : ℝ) ≤ (2 * ((p.1 : ℕ) : ℝ) + 2) * π / 64 := by positivity
    have hpow := pow_le_pow_left₀ (add_nonneg hr0 hm0)
      (add_le_add (hρ p.2.2.1) (le_refl ((2 * ((p.1 : ℕ) : ℝ) + 2) * π / 64))) e
    have ha := basisRadialAmplitude_nonneg (k p.2.2.1) (l p.2.2.1) (α p.2.2.1) p.2.1
    have hc : 0 ≤ |w p.2.2.1| * |Q.coefficient (compensationSlot i p.2.1) p.1 p.2.2.2| *
        basisRadialAmplitude (k p.2.2.1) (l p.2.2.1) (α p.2.2.1) p.2.1 :=
      mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) ha
    refine (mul_le_mul hJ (mul_le_mul_of_nonneg_left hpow hc)
      (mul_nonneg hc (pow_nonneg (add_nonneg hr0 hm0) e))
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).trans (le_of_eq ?_)
    simp only [gramTermWeight]
    ring
  have hsum := IteratedDerivBoundOn.finsetSum (t := Finset.univ)
    (f := fun p r ↦ gramRadialTerm Q k l α w i p r * frameAngularIntegral k l i p Θ)
    (fun p _ ↦ (contDiff_gramRadialTerm Q k l α w i p).mul contDiff_const) fun p _ ↦ hterm p
  refine (hsum.congr (funext fun r ↦ (frameAngularPairing_eq_sum Q k l α w i hΘ r).symm)).mono
    fun e ↦ ?_
  refine (sum_mul_weight_le (gramTermWeight Q k l α w i)
    (fun m : Fin M ↦ √2 * (ρ + (2 * (m : ℝ) + 2) * π / 64) ^ e) qw (fun m ↦ by positivity)
    (sum_gramTermWeight_le Q k l α w hqw i)).trans (le_of_eq ?_)
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ ↦ by ring

/-! ### The published compensation -/

/-- The sums of the derivative bounds with base rate `25 / 4` are nonnegative. -/
theorem frameWeight_nonneg (e : ℕ) :
    0 ≤ ∑ m : Fin 300, gramQBudget m * (25 / 4 + (2 * (m : ℝ) + 2) * π / 64) ^ e :=
  Finset.sum_nonneg fun m _ ↦ mul_nonneg (by unfold gramQBudget; positivity) (by positivity)

/-- **The derivative bounds of the published angular pairing.** For a combination whose basis
functions have rates at most `25 / 4`, every derivative of row `i` of the published `Q c` paired
with `Θ` is bounded on `[0, 32]` by `√2 A ∑ₘ qₘ (25 / 4 + (2m + 2) π / 64) ^ k`. -/
theorem iteratedDerivBoundOn_frameAngularPairing_published (k : ι → ModeKind) (l : ι → ℕ)
    (α w : ι → ℝ) (hr : ∀ a, basisRadialRate 32 (l a) (α a) ≤ 25 / 4) (i : Fin 3)
    {Θ : ℝ → ℝ} (hΘ : Continuous Θ) (hΘ1 : ∀ θ, |Θ θ| ≤ 1) :
    IteratedDerivBoundOn (fun r ↦ ∫ θ in (0 : ℝ)..π,
      (∑ j, gramMatrix publishedCompensation r θ i j * combinationFrame k l α w r θ j) *
        Θ θ * sin θ) (Icc 0 32)
      fun e ↦ √2 * gramAmplitude k l α w *
        ∑ m : Fin 300, gramQBudget m * (25 / 4 + (2 * (m : ℝ) + 2) * π / 64) ^ e :=
  iteratedDerivBoundOn_frameAngularPairing publishedCompensation k l α w i hΘ hΘ1
    (by norm_num) hr (qw := fun m ↦ gramQBudget m)
    (fun s m ↦ sum_abs_publishedCompensation_coefficient_le s m)

/-- `√2 ≤ 1.415`. -/
theorem sqrt_two_le_1415 : √2 ≤ 1415 / 1000 :=
  Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩

/-! ### The approximate eigenfunctions -/

/-- **The derivative bounds of the angular pairing of the odd approximate eigenfunctions.** Every
derivative of row `i` of `Q ψ̄_a` paired with `Θ` is bounded on `[0, 32]` by
`2000 √2 ∑ₘ qₘ (25 / 4 + (2m + 2) π / 64) ^ k`. -/
theorem iteratedDerivBoundOn_oddFrameAngularPairing (a : Fin 25) (i : Fin 3) {Θ : ℝ → ℝ}
    (hΘ : Continuous Θ) (hΘ1 : ∀ θ, |Θ θ| ≤ 1) :
    IteratedDerivBoundOn (fun r ↦ ∫ θ in (0 : ℝ)..π,
      (∑ j, gramMatrix publishedCompensation r θ i j *
        oddCombinationFrame (fun m ↦ eigenvectorNormalization * oddEigenvectors m a)
          oddRoot r θ j) * Θ θ * sin θ) (Icc 0 32)
      fun e ↦ √2 * 2000 *
        ∑ m : Fin 300, gramQBudget m * (25 / 4 + (2 * (m : ℝ) + 2) * π / 64) ^ e := by
  have hA : gramAmplitude (fun m ↦ (oddMode m).kind) (fun m ↦ (oddMode m).degree) oddRoot
      (fun m ↦ eigenvectorNormalization * oddEigenvectors m a) ≤ 2000 :=
    oddGramAmplitude_le a
  exact (iteratedDerivBoundOn_frameAngularPairing_published (fun m ↦ (oddMode m).kind)
    (fun m ↦ (oddMode m).degree) oddRoot
    (fun m ↦ eigenvectorNormalization * oddEigenvectors m a) oddRate_le i hΘ hΘ1).mono
    fun e ↦ mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA (Real.sqrt_nonneg _))
      (frameWeight_nonneg e)

/-- **The derivative bounds of the angular pairing of the even approximate eigenfunctions.**
Every derivative of row `i` of `Q ψ̄_a` paired with `Θ` is bounded on `[0, 32]` by
`20000 √2 ∑ₘ qₘ (25 / 4 + (2m + 2) π / 64) ^ k`. -/
theorem iteratedDerivBoundOn_evenFrameAngularPairing (a : Fin 19) (i : Fin 3) {Θ : ℝ → ℝ}
    (hΘ : Continuous Θ) (hΘ1 : ∀ θ, |Θ θ| ≤ 1) :
    IteratedDerivBoundOn (fun r ↦ ∫ θ in (0 : ℝ)..π,
      (∑ j, gramMatrix publishedCompensation r θ i j *
        evenCombinationFrame (fun m ↦ eigenvectorNormalization * evenEigenvectors m a)
          evenRoot r θ j) * Θ θ * sin θ) (Icc 0 32)
      fun e ↦ √2 * 20000 *
        ∑ m : Fin 300, gramQBudget m * (25 / 4 + (2 * (m : ℝ) + 2) * π / 64) ^ e := by
  have hA : gramAmplitude (fun m ↦ (evenMode m).kind) (fun m ↦ (evenMode m).degree) evenRoot
      (fun m ↦ eigenvectorNormalization * evenEigenvectors m a) ≤ 20000 :=
    evenGramAmplitude_le a
  exact (iteratedDerivBoundOn_frameAngularPairing_published (fun m ↦ (evenMode m).kind)
    (fun m ↦ (evenMode m).degree) evenRoot
    (fun m ↦ eigenvectorNormalization * evenEigenvectors m a) evenRate_le i hΘ
      hΘ1).mono
    fun e ↦ mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA (Real.sqrt_nonneg _))
      (frameWeight_nonneg e)

end NavierStokes.Nonuniqueness.Ball
