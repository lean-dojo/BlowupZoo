/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.GramIntegrand
public import NavierStokes.Nonuniqueness.Ball.QGram.GramBudget

/-!
# Derivative bounds and quadrature of the Gram integrand

Each term `uᵢₚ(r) vᵢₚ'(r) Iᵢₚₚ'` of the separated radial integrand of two combinations
(`gramRadialFunction_combination_eq`) is a product of two radial factors of basis functions, two
radial modes of the compensation entries and an angular integral. With rates `(l + |α|) / 32` of
the basis functions at most `ρ`, the rates `(2m + 2) π / 64` of the radial modes, coefficient
budgets `∑ₙ |qₛₘₙ| ≤ qₘ` of the stored entries and the amplitudes `A`, `A'` of the
combinations, the Leibniz rule bounds every derivative of the integrand `f` on `[0, 32]`
(`iteratedDerivBoundOn_gramRadialFunction`):
`|f⁽ᵏ⁾| ≤ 3 · 32² A A' ∑ₘ ∑ₘ' qₘ qₘ' (2 / 32 + 2ρ + (2m + 2) π / 64 + (2m' + 2) π / 64) ^ k`.
The factor `3` counts the rows of `Q`, `32²` and `2 / 32` come from `r²`.

For the published compensation and `ρ = 25 / 4` the double sums are certified in
`NavierStokes.Nonuniqueness.Ball.QGram.GramBudget`: at most `1.7 · 10 ^ 109` at order `64` and
`2400` at order `1` (`abs_iteratedDeriv_gramRadialFunction_published_le`). The 32-point radial rule
on `40` panels of `[0, 32]` then gives the pairing as `2π` times the rule value of node values `y`
within `e` of `f`, up to `2π` times the error budget (`abs_integral_ball_gram_combination_sub_le`),
whose remainder terms are at most `A A' / 2 ^ 64` (`ballQuadratureError_gram_le`,
`abs_integral_ball_gram_combination_sub_le'`). The odd and even closed forms
(`abs_integral_ball_gram_oddCombination_sub_le'`, `abs_integral_ball_gram_evenCombination_sub_le'`)
hold for every choice of roots with the parameters of basis functions and rates at most `25 / 4`,
among them the exact roots `oddRoot` and `evenRoot`.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Ball

open MeasureTheory Set Metric Real Finset
open PDE.Analysis PDE.Fluid.Stokes.Ball NavierStokes.SpectralProfile
open CAS.Continuum CAS.Continuum.HermiteRule
open scoped RealInnerProductSpace ContDiff

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-! ### Derivative bounds -/

omit [Fintype ι] in
/-- The radial factor of the term `p = (m, j, a, n)` has the bounds
`|wₐ qₘₙ| aₐⱼ (ρₐ + (2m + 2) π / 64) ^ k` on `[0, 32]`. -/
theorem iteratedDerivBoundOn_gramRadialTerm {M L : ℕ} (Q : CompensationCoefficients M L)
    (k : ι → ModeKind) (l : ι → ℕ) (α w : ι → ℝ) (i : Fin 3) (p : Fin M × Fin 3 × ι × Fin L) :
    IteratedDerivBoundOn (gramRadialTerm Q k l α w i p) (Icc 0 32) fun e ↦
      |w p.2.2.1| * |Q.coefficient (compensationSlot i p.2.1) p.1 p.2.2.2| *
        basisRadialAmplitude (k p.2.2.1) (l p.2.2.1) (α p.2.2.1) p.2.1 *
          (basisRadialRate 32 (l p.2.2.1) (α p.2.2.1) + (2 * (p.1 : ℝ) + 2) * π / 64) ^ e := by
  have h32 : (0 : ℝ) < 32 := by norm_num
  have hR := iteratedDerivBoundOn_basisFrameRadial h32 (k p.2.2.1) (l p.2.2.1) (α p.2.2.1) p.2.1
  have hm := iteratedDerivBoundOn_compensationRadialMode_rate (compensationSlot i p.2.1) p.1
    (Icc (0 : ℝ) 32)
  have hprod := (hR.mul_pow (contDiff_basisFrameRadial _ _ _ _ _)
    ((contDiff_compensationRadialMode _ _).comp (by fun_prop)) hm).const_mul
      (w p.2.2.1 * Q.coefficient (compensationSlot i p.2.1) p.1 p.2.2.2)
  refine (hprod.congr rfl).mono fun e ↦ le_of_eq ?_
  rw [abs_mul]
  ring

/-- The weight `|wₐ| |qₘₙ| aₐⱼ ‖Sₐⱼ‖` of the term `p = (m, j, a, n)` of row `i`. -/
def gramTermWeight {M L : ℕ} (Q : CompensationCoefficients M L) (k : ι → ModeKind)
    (l : ι → ℕ) (α w : ι → ℝ) (i : Fin 3) (p : Fin M × Fin 3 × ι × Fin L) : ℝ :=
  |w p.2.2.1| * |Q.coefficient (compensationSlot i p.2.1) p.1 p.2.2.2| *
    basisRadialAmplitude (k p.2.2.1) (l p.2.2.1) (α p.2.2.1) p.2.1 *
      √(angularNormSq (k p.2.2.1) (l p.2.2.1) p.2.1)

omit [Fintype ι] in
/-- The weights of the terms are nonnegative. -/
theorem gramTermWeight_nonneg {M L : ℕ} (Q : CompensationCoefficients M L) (k : ι → ModeKind)
    (l : ι → ℕ) (α w : ι → ℝ) (i : Fin 3) (p : Fin M × Fin 3 × ι × Fin L) :
    0 ≤ gramTermWeight Q k l α w i p :=
  mul_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    (basisRadialAmplitude_nonneg _ _ _ _)) (Real.sqrt_nonneg _)

/-- The weights of the terms of one radial mode sum to at most `qₘ` times the amplitude of the
combination, for coefficient budgets `∑ₙ |qₛₘₙ| ≤ qₘ`. -/
theorem sum_gramTermWeight_le {M L : ℕ} (Q : CompensationCoefficients M L) (k : ι → ModeKind)
    (l : ι → ℕ) (α w : ι → ℝ) {qw : Fin M → ℝ}
    (hqw : ∀ s m, ∑ n, |Q.coefficient s m n| ≤ qw m) (i : Fin 3) (m : Fin M) :
    ∑ t : Fin 3 × ι × Fin L, gramTermWeight Q k l α w i (m, t) ≤
      qw m * gramAmplitude k l α w := by
  set c : Fin 3 → ι → ℝ := fun j a ↦ |w a| * basisRadialAmplitude (k a) (l a) (α a) j *
    √(angularNormSq (k a) (l a) j) with hc
  have hc0 (j : Fin 3) (a : ι) : 0 ≤ c j a :=
    mul_nonneg (mul_nonneg (abs_nonneg _) (basisRadialAmplitude_nonneg _ _ _ _))
      (Real.sqrt_nonneg _)
  calc ∑ t : Fin 3 × ι × Fin L, gramTermWeight Q k l α w i (m, t)
      = ∑ j, ∑ a, c j a * ∑ n, |Q.coefficient (compensationSlot i j) m n| := by
        simp only [Fintype.sum_prod_type, gramTermWeight, hc, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun a _ ↦
          Finset.sum_congr rfl fun n _ ↦ ?_
        ring
    _ ≤ ∑ j, ∑ a, c j a * qw m :=
        Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun a _ ↦
          mul_le_mul_of_nonneg_left (hqw _ m) (hc0 j a)
    _ = qw m * gramAmplitude k l α w := by
        simp only [gramAmplitude, gramModeAmplitude, hc, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        ring

/-- The collection of the bounds of the terms: the weights of two radial modes sum to at most
the coefficient budgets times the amplitudes. -/
theorem sum_sum_sum_weight_le {M : ℕ} {T T' : Type*} [Fintype T] [Fintype T']
    (X : Fin 3 → Fin M × T → ℝ) (X' : Fin 3 → Fin M × T' → ℝ) (Z : Fin M → Fin M → ℝ)
    (qw : Fin M → ℝ) {A A' : ℝ} (hX : ∀ i p, 0 ≤ X i p) (hX' : ∀ i p, 0 ≤ X' i p)
    (hZ : ∀ m m', 0 ≤ Z m m') (hA : ∀ i m, ∑ t, X i (m, t) ≤ qw m * A)
    (hA' : ∀ i m, ∑ t, X' i (m, t) ≤ qw m * A') :
    ∑ i, ∑ p, ∑ p', X i p * X' i p' * Z p.1 p'.1 ≤
      3 * (A * A') * ∑ m, ∑ m', qw m * qw m' * Z m m' := by
  have h (i : Fin 3) : ∑ p, ∑ p', X i p * X' i p' * Z p.1 p'.1 =
      ∑ m, ∑ m', Z m m' * ((∑ t, X i (m, t)) * ∑ t', X' i (m', t')) := by
    simp only [Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_comm.trans ?_
    refine Finset.sum_congr rfl fun m' _ ↦ Finset.sum_comm.trans ?_
    refine Finset.sum_congr rfl fun t' _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
    ring
  have hle (i : Fin 3) : ∑ p, ∑ p', X i p * X' i p' * Z p.1 p'.1 ≤
      (A * A') * ∑ m, ∑ m', qw m * qw m' * Z m m' := by
    rw [h, Finset.mul_sum]
    refine Finset.sum_le_sum fun m _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun m' _ ↦ ?_
    have h1 := hA i m
    have h2 := hA' i m'
    have h0 : 0 ≤ ∑ t, X i (m, t) := Finset.sum_nonneg fun t _ ↦ hX i _
    have h0' : 0 ≤ ∑ t, X' i (m', t) := Finset.sum_nonneg fun t _ ↦ hX' i _
    calc Z m m' * ((∑ t, X i (m, t)) * ∑ t', X' i (m', t'))
        ≤ Z m m' * ((qw m * A) * (qw m' * A')) :=
          mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 h0' (h0.trans h1)) (hZ m m')
      _ = _ := by ring
  calc ∑ i, ∑ p, ∑ p', X i p * X' i p' * Z p.1 p'.1
      ≤ ∑ _i : Fin 3, (A * A') * ∑ m, ∑ m', qw m * qw m' * Z m m' :=
        Finset.sum_le_sum fun i _ ↦ hle i
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

/-- **Derivative bounds of the Gram integrand.** For two combinations whose basis functions have
rates `(l + |α|) / 32` at most `ρ`, and coefficient budgets `∑ₙ |qₛₘₙ| ≤ qₘ` of every stored
entry, every derivative of the radial integrand is bounded on `[0, 32]` by
`3 · 32² A A' ∑ₘ ∑ₘ' qₘ qₘ' (2 / 32 + 2ρ + (2m + 2) π / 64 + (2m' + 2) π / 64) ^ k`, with the
amplitudes `A`, `A'` of the combinations. -/
theorem iteratedDerivBoundOn_gramRadialFunction {M L : ℕ} (Q : CompensationCoefficients M L)
    (k : ι → ModeKind) (l : ι → ℕ) (α w : ι → ℝ) (k' : κ → ModeKind) (l' : κ → ℕ)
    (α' w' : κ → ℝ) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ∀ a, basisRadialRate 32 (l a) (α a) ≤ ρ)
    (hρ' : ∀ b, basisRadialRate 32 (l' b) (α' b) ≤ ρ) {qw : Fin M → ℝ}
    (hqw : ∀ s m, ∑ n, |Q.coefficient s m n| ≤ qw m) :
    IteratedDerivBoundOn (gramRadialFunction Q (combinationFrame k l α w)
      (combinationFrame k' l' α' w')) (Icc 0 32) fun e ↦
        3 * 32 ^ 2 * (gramAmplitude k l α w * gramAmplitude k' l' α' w') *
          ∑ m : Fin M, ∑ m' : Fin M, qw m * qw m' *
            (2 / 32 + 2 * ρ + (2 * (m : ℝ) + 2) * π / 64 + (2 * (m' : ℝ) + 2) * π / 64) ^ e := by
  set σ : Fin M → Fin M → ℝ := fun m m' ↦
    2 * ρ + (2 * (m : ℝ) + 2) * π / 64 + (2 * (m' : ℝ) + 2) * π / 64 with hσ
  set X := gramTermWeight Q k l α w with hX
  set X' := gramTermWeight Q k' l' α' w' with hX'
  set h : Fin 3 → Fin M × Fin 3 × ι × Fin L → Fin M × Fin 3 × κ × Fin L → ℝ → ℝ :=
    fun i p p' r ↦ gramRadialTerm Q k l α w i p r * gramRadialTerm Q k' l' α' w' i p' r *
      gramAngularIntegral k l k' l' i p p' with hh
  have hhc (i : Fin 3) (p : Fin M × Fin 3 × ι × Fin L) (p' : Fin M × Fin 3 × κ × Fin L) :
      ContDiff ℝ ∞ (h i p p') :=
    ((contDiff_gramRadialTerm Q k l α w i p).mul
      (contDiff_gramRadialTerm Q k' l' α' w' i p')).mul contDiff_const
  have hterm (i : Fin 3) (p : Fin M × Fin 3 × ι × Fin L) (p' : Fin M × Fin 3 × κ × Fin L) :
      IteratedDerivBoundOn (h i p p') (Icc 0 32) fun e ↦ X i p * X' i p' * σ p.1 p'.1 ^ e := by
    have hu := iteratedDerivBoundOn_gramRadialTerm Q k l α w i p
    have hv := iteratedDerivBoundOn_gramRadialTerm Q k' l' α' w' i p'
    have huv := (hu.mul_pow (contDiff_gramRadialTerm Q k l α w i p)
      (contDiff_gramRadialTerm Q k' l' α' w' i p') hv).const_mul
        (gramAngularIntegral k l k' l' i p p')
    refine (huv.congr (funext fun r ↦ by simp only [hh]; ring)).mono fun e ↦ ?_
    have hI := abs_gramAngularIntegral_le k l k' l' i p p'
    have hr0 := basisRadialRate_nonneg (by norm_num : (0 : ℝ) < 32) (l p.2.2.1) (α p.2.2.1)
    have hr0' := basisRadialRate_nonneg (by norm_num : (0 : ℝ) < 32) (l' p'.2.2.1) (α' p'.2.2.1)
    have hm0 : (0 : ℝ) ≤ (2 * ((p.1 : ℕ) : ℝ) + 2) * π / 64 := by positivity
    have hm0' : (0 : ℝ) ≤ (2 * ((p'.1 : ℕ) : ℝ) + 2) * π / 64 := by positivity
    have hrate : basisRadialRate 32 (l p.2.2.1) (α p.2.2.1) + (2 * ((p.1 : ℕ) : ℝ) + 2) * π / 64 +
        (basisRadialRate 32 (l' p'.2.2.1) (α' p'.2.2.1) + (2 * ((p'.1 : ℕ) : ℝ) + 2) * π / 64) ≤
        σ p.1 p'.1 := by
      simp only [hσ]
      linarith [hρ p.2.2.1, hρ' p'.2.2.1]
    have hpow := pow_le_pow_left₀ (by positivity) hrate e
    have ha := basisRadialAmplitude_nonneg (k p.2.2.1) (l p.2.2.1) (α p.2.2.1) p.2.1
    have ha' := basisRadialAmplitude_nonneg (k' p'.2.2.1) (l' p'.2.2.1) (α' p'.2.2.1) p'.2.1
    calc |gramAngularIntegral k l k' l' i p p'| *
          (|w p.2.2.1| * |Q.coefficient (compensationSlot i p.2.1) p.1 p.2.2.2| *
            basisRadialAmplitude (k p.2.2.1) (l p.2.2.1) (α p.2.2.1) p.2.1 *
          (|w' p'.2.2.1| * |Q.coefficient (compensationSlot i p'.2.1) p'.1 p'.2.2.2| *
            basisRadialAmplitude (k' p'.2.2.1) (l' p'.2.2.1) (α' p'.2.2.1) p'.2.1) *
          (basisRadialRate 32 (l p.2.2.1) (α p.2.2.1) + (2 * ((p.1 : ℕ) : ℝ) + 2) * π / 64 +
            (basisRadialRate 32 (l' p'.2.2.1) (α' p'.2.2.1) +
              (2 * ((p'.1 : ℕ) : ℝ) + 2) * π / 64)) ^ e)
        ≤ (√(angularNormSq (k p.2.2.1) (l p.2.2.1) p.2.1) *
            √(angularNormSq (k' p'.2.2.1) (l' p'.2.2.1) p'.2.1)) *
          (|w p.2.2.1| * |Q.coefficient (compensationSlot i p.2.1) p.1 p.2.2.2| *
            basisRadialAmplitude (k p.2.2.1) (l p.2.2.1) (α p.2.2.1) p.2.1 *
          (|w' p'.2.2.1| * |Q.coefficient (compensationSlot i p'.2.1) p'.1 p'.2.2.2| *
            basisRadialAmplitude (k' p'.2.2.1) (l' p'.2.2.1) (α' p'.2.2.1) p'.2.1) *
          σ p.1 p'.1 ^ e) := by
          refine mul_le_mul hI (mul_le_mul_of_nonneg_left hpow (by positivity)) (by positivity)
            (by positivity)
      _ = X i p * X' i p' * σ p.1 p'.1 ^ e := by
          simp only [hX, hX', gramTermWeight]
          ring
  have hsq : ContDiff ℝ ∞ fun x : ℝ ↦ x ^ 2 := by fun_prop
  have hpow := iteratedDerivBoundOn_pow (by norm_num : (0 : ℝ) < 32) (s := Icc 0 32)
    (fun x hx ↦ by rw [abs_of_nonneg hx.1]; exact hx.2) 2
  have hfull := IteratedDerivBoundOn.finsetSum (t := Finset.univ)
    (f := fun i r ↦ ∑ p, ∑ p', r ^ 2 * h i p p' r)
    (fun i _ ↦ ContDiff.sum fun p _ ↦ ContDiff.sum fun p' _ ↦ hsq.mul (hhc i p p'))
    fun i _ ↦ IteratedDerivBoundOn.finsetSum (t := Finset.univ)
      (f := fun p r ↦ ∑ p', r ^ 2 * h i p p' r)
      (fun p _ ↦ ContDiff.sum fun p' _ ↦ hsq.mul (hhc i p p'))
      fun p _ ↦ IteratedDerivBoundOn.finsetSum (t := Finset.univ)
        (f := fun p' r ↦ r ^ 2 * h i p p' r) (fun p' _ ↦ hsq.mul (hhc i p p'))
        fun p' _ ↦ hpow.mul_pow hsq (hhc i p p') (hterm i p p')
  have hfun : (fun r ↦ ∑ i, ∑ p, ∑ p', r ^ 2 * h i p p' r) =
      gramRadialFunction Q (combinationFrame k l α w) (combinationFrame k' l' α' w') := by
    funext r
    rw [gramRadialFunction_combination_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.mul_sum]
  refine (hfull.congr hfun).mono fun e ↦ ?_
  set Z : Fin M → Fin M → ℝ := fun m m' ↦
    (2 / 32 + 2 * ρ + (2 * (m : ℝ) + 2) * π / 64 + (2 * (m' : ℝ) + 2) * π / 64) ^ e with hZ
  have hZ0 (m m' : Fin M) : 0 ≤ Z m m' := by
    simp only [hZ]
    positivity
  have hbase (m m' : Fin M) : ((2 : ℕ) : ℝ) / 32 + σ m m' =
      2 / 32 + 2 * ρ + (2 * (m : ℝ) + 2) * π / 64 + (2 * (m' : ℝ) + 2) * π / 64 := by
    simp only [hσ]
    push_cast
    ring
  calc ∑ i, ∑ p, ∑ p', (32 : ℝ) ^ 2 * (X i p * X' i p') * (((2 : ℕ) : ℝ) / 32 + σ p.1 p'.1) ^ e
      = 32 ^ 2 * ∑ i, ∑ p, ∑ p', X i p * X' i p' * Z p.1 p'.1 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p' _ ↦ ?_
        rw [hbase]
        ring
    _ ≤ 32 ^ 2 * (3 * (gramAmplitude k l α w * gramAmplitude k' l' α' w') *
          ∑ m, ∑ m', qw m * qw m' * Z m m') :=
        mul_le_mul_of_nonneg_left (sum_sum_sum_weight_le X X' Z qw
          (gramTermWeight_nonneg Q k l α w) (gramTermWeight_nonneg Q k' l' α' w') hZ0
          (fun i m ↦ sum_gramTermWeight_le Q k l α w hqw i m)
          (fun i m ↦ sum_gramTermWeight_le Q k' l' α' w' hqw i m)) (by positivity)
    _ = _ := by
        simp only [hZ]
        ring

/-! ### Quadrature -/

/-- Every panel of the composite rule with `P` panels lies in `[0, 32]`. -/
theorem mem_Icc_of_mem_panel {P p : ℕ} (hp : p < P) {z : ℝ}
    (hz : z ∈ Icc (panelPoint 0 32 P p) (panelPoint 0 32 P (p + 1))) : z ∈ Icc (0 : ℝ) 32 := by
  unfold panelPoint at hz
  have hP : (0 : ℝ) < P := by exact_mod_cast (show 0 < P by omega)
  have hp' : ((p : ℕ) : ℝ) + 1 ≤ P := by exact_mod_cast hp
  have h0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  obtain ⟨h1, h2⟩ := hz
  push_cast at h2
  constructor
  · have : 0 ≤ (p : ℝ) * ((32 - 0) / P) := by positivity
    linarith
  · have : ((p : ℝ) + 1) * ((32 - 0) / P) ≤ 32 := by
      rw [mul_div_assoc', div_le_iff₀ hP]
      nlinarith
    linarith

/-- **Certified quadrature of the Gram entries.** For two combinations of basis functions, the
pairing `∫_{B(0,32)} ⟪Q ψ, Q ψ'⟫` lies in `[2π (c - ε), 2π (c + ε)]` for the composite rule
value `c` and error budget `ε` of the radial integrand. -/
theorem integral_ball_gram_combination_mem {M L : ℕ} (Q : CompensationCoefficients M L) {n : ℕ}
    (q : HermiteRule n) (hq : q.Valid) {P : ℕ} (hP : 0 < P)
    {k : ι → ModeKind} {l : ι → ℕ} {α : ι → ℝ} (hPa : ∀ a, BasisParameters (k a) (l a) (α a))
    (w : ι → ℝ) {k' : κ → ModeKind} {l' : κ → ℕ} {α' : κ → ℝ}
    (hPa' : ∀ b, BasisParameters (k' b) (l' b) (α' b)) (w' : κ → ℝ) (B D : ℕ → ℝ)
    (hB : ∀ p < P, ∀ x ∈ Icc (panelPoint 0 32 P p) (panelPoint 0 32 P (p + 1)),
      |iteratedDeriv (2 * n) (gramRadialFunction Q (combinationFrame k l α w)
        (combinationFrame k' l' α' w')) x| ≤ B p)
    (hD : ∀ p < P, ∀ x ∈ Icc (panelPoint 0 32 P p) (panelPoint 0 32 P (p + 1)),
      |deriv (gramRadialFunction Q (combinationFrame k l α w)
        (combinationFrame k' l' α' w')) x| ≤ D p)
    (y e : ℕ → Fin n → ℝ)
    (hy : ∀ p < P, ∀ i, |gramRadialFunction Q (combinationFrame k l α w)
      (combinationFrame k' l' α' w') (q.panelNode 0 32 P p i) - y p i| ≤ e p i) :
    ∫ x in ball (0 : ℝ^3) 32,
      ⟪Q.cartesianOperator x (∑ a, w a • besselBasis 32 (k a) (l a) (α a) x),
        Q.cartesianOperator x (∑ b, w' b • besselBasis 32 (k' b) (l' b) (α' b) x)⟫ ∈
      Icc (2 * π * (ballQuadratureValue q 32 P y - ballQuadratureError q 32 P B D e))
        (2 * π * (ballQuadratureValue q 32 P y + ballQuadratureError q 32 P B D e)) := by
  rw [integral_ball_gram_combination_eq Q hPa w hPa' w']
  have hc := q.abs_integral_sub_composite_le hq
    (contDiff_gramRadialFunction_combination Q k l α w k' l' α' w')
    (by norm_num : (0 : ℝ) < 32) hP B D hB hD y e hy
  simp only [sub_zero] at hc
  have h' := abs_le.mp hc
  have hpi : 0 ≤ 2 * π := by positivity
  constructor
  · exact mul_le_mul_of_nonneg_left (by unfold ballQuadratureValue ballQuadratureError; linarith)
      hpi
  · exact mul_le_mul_of_nonneg_left (by unfold ballQuadratureValue ballQuadratureError; linarith)
      hpi

/-- **The certified derivative bounds of the published Gram integrand.** For rates at most
`25 / 4`, the derivative of order `64` is at most `3 · 32² · 1.7 · 10 ^ 109 A A'` and the first
derivative at most `3 · 32² · 2400 A A'` on `[0, 32]`. -/
theorem abs_iteratedDeriv_gramRadialFunction_published_le (k : ι → ModeKind) (l : ι → ℕ)
    (α w : ι → ℝ) (k' : κ → ModeKind) (l' : κ → ℕ) (α' w' : κ → ℝ)
    (hr : ∀ a, basisRadialRate 32 (l a) (α a) ≤ 25 / 4)
    (hr' : ∀ b, basisRadialRate 32 (l' b) (α' b) ≤ 25 / 4) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 32) :
    |iteratedDeriv 64 (gramRadialFunction publishedCompensation (combinationFrame k l α w)
        (combinationFrame k' l' α' w')) x| ≤
        3 * 32 ^ 2 * (gramAmplitude k l α w * gramAmplitude k' l' α' w') * (17 * 10 ^ 108) ∧
      |deriv (gramRadialFunction publishedCompensation (combinationFrame k l α w)
        (combinationFrame k' l' α' w')) x| ≤
        3 * 32 ^ 2 * (gramAmplitude k l α w * gramAmplitude k' l' α' w') * 2400 := by
  have h := iteratedDerivBoundOn_gramRadialFunction publishedCompensation k l α w k' l' α' w'
    (ρ := 25 / 4) (by norm_num) hr hr' (qw := fun m ↦ gramQBudget m)
    (fun s m ↦ sum_abs_publishedCompensation_coefficient_le s m)
  have hA : 0 ≤ 3 * 32 ^ 2 * (gramAmplitude k l α w * gramAmplitude k' l' α' w') :=
    mul_nonneg (by norm_num) (mul_nonneg (gramAmplitude_nonneg _ _ _ _)
      (gramAmplitude_nonneg _ _ _ _))
  refine ⟨(h 64 x hx).trans (mul_le_mul_of_nonneg_left gramWeight_64_le hA), ?_⟩
  rw [← iteratedDeriv_one]
  exact (h 1 x hx).trans (mul_le_mul_of_nonneg_left gramWeight_one_le hA)

/-- **The certified quadrature of the published Gram entries with `40` panels.** -/
theorem abs_integral_ball_gram_combination_sub_le {k : ι → ModeKind} {l : ι → ℕ}
    {α : ι → ℝ} (hPa : ∀ a, BasisParameters (k a) (l a) (α a))
    (hr : ∀ a, basisRadialRate 32 (l a) (α a) ≤ 25 / 4) (w : ι → ℝ) {k' : κ → ModeKind}
    {l' : κ → ℕ} {α' : κ → ℝ} (hPa' : ∀ b, BasisParameters (k' b) (l' b) (α' b))
    (hr' : ∀ b, basisRadialRate 32 (l' b) (α' b) ≤ 25 / 4) (w' : κ → ℝ) (y e : ℕ → Fin 32 → ℝ)
    (hy : ∀ p < 40, ∀ i, |gramRadialFunction publishedCompensation (combinationFrame k l α w)
      (combinationFrame k' l' α' w') (radialRule.panelNode 0 32 40 p i) - y p i| ≤ e p i) :
    |(∫ x in ball (0 : ℝ^3) 32,
      ⟪publishedCompensation.cartesianOperator x (∑ a, w a • besselBasis 32 (k a) (l a) (α a) x),
        publishedCompensation.cartesianOperator x
          (∑ b, w' b • besselBasis 32 (k' b) (l' b) (α' b) x)⟫) -
        2 * π * ballQuadratureValue radialRule 32 40 y| ≤
      2 * π * ballQuadratureError radialRule 32 40
        (fun _ ↦ 3 * 32 ^ 2 * (gramAmplitude k l α w * gramAmplitude k' l' α' w') *
          (17 * 10 ^ 108))
        (fun _ ↦ 3 * 32 ^ 2 * (gramAmplitude k l α w * gramAmplitude k' l' α' w') * 2400) e := by
  have hmem := integral_ball_gram_combination_mem publishedCompensation radialRule
    radialRule_valid (P := 40) (by norm_num) hPa w hPa' w' _ _
    (fun p hp x hx ↦ (abs_iteratedDeriv_gramRadialFunction_published_le k l α w k' l' α' w'
      hr hr' (mem_Icc_of_mem_panel hp hx)).1)
    (fun p hp x hx ↦ (abs_iteratedDeriv_gramRadialFunction_published_le k l α w k' l' α' w'
      hr hr' (mem_Icc_of_mem_panel hp hx)).2) y e hy
  obtain ⟨h1, h2⟩ := hmem
  rw [mul_sub] at h1
  rw [mul_add] at h2
  rw [abs_le]
  constructor <;> linarith

/-- The remainder constant of the composite rule with `40` panels for the published Gram
integrand. -/
theorem gram_remainder_constant_le :
    40 * ((32 / 40 / 2 : ℝ) ^ 2 * (3 * 32 ^ 2 * 2400) * (1 / 10 ^ 29) +
      (32 / 40 / 2 : ℝ) ^ (2 * 32 + 1) * ((3 * 32 ^ 2 * (17 * 10 ^ 108)) /
        ((2 * 32).factorial : ℝ) * (17 / 10 ^ 20))) ≤ 1 / 2 ^ 64 := by
  have hf : (2 * 32).factorial =
      126886932185884164103433389335161480802865516174545192198801894375214704230400000000000000 :=
    rfl
  rw [hf]
  norm_num

/-- **The error budget of the published Gram entries.** With `40` panels the remainder terms of
the composite rule are at most `X / 2 ^ 64` for `X = A A'`. -/
theorem ballQuadratureError_gram_le {X : ℝ} (hX : 0 ≤ X) (e : ℕ → Fin 32 → ℝ) :
    ballQuadratureError radialRule 32 40 (fun _ ↦ 3 * 32 ^ 2 * X * (17 * 10 ^ 108))
        (fun _ ↦ 3 * 32 ^ 2 * X * 2400) e ≤
      ∑ p ∈ range 40, 32 / 40 / 2 * ∑ i, |(radialRule.weight i : ℝ)| * e p i + X / 2 ^ 64 := by
  unfold ballQuadratureError
  simp only [Nat.cast_ofNat]
  rw [sum_add_distrib]
  refine add_le_add le_rfl ?_
  rw [sum_const, card_range, nsmul_eq_mul]
  have hs : (radialRule.slopeMass : ℝ) ≤ 1 / 10 ^ 29 := by
    have h := (Rat.cast_le (K := ℝ)).mpr radialRule_slopeMass_le
    push_cast at h
    exact h
  have hn : (radialRule.nodalSquareIntegral : ℝ) ≤ 17 / 10 ^ 20 := by
    have h := (Rat.cast_le (K := ℝ)).mpr radialRule_nodalSquareIntegral_le
    push_cast at h
    exact h
  calc ((40 : ℕ) : ℝ) * ((32 / 40 / 2 : ℝ) ^ 2 * (3 * 32 ^ 2 * X * 2400) * radialRule.slopeMass +
        (32 / 40 / 2 : ℝ) ^ (2 * 32 + 1) * (3 * 32 ^ 2 * X * (17 * 10 ^ 108) /
          ((2 * 32).factorial : ℝ) * radialRule.nodalSquareIntegral))
      ≤ 40 * ((32 / 40 / 2 : ℝ) ^ 2 * (3 * 32 ^ 2 * X * 2400) * (1 / 10 ^ 29) +
        (32 / 40 / 2 : ℝ) ^ (2 * 32 + 1) * (3 * 32 ^ 2 * X * (17 * 10 ^ 108) /
          ((2 * 32).factorial : ℝ) * (17 / 10 ^ 20))) := by
        push_cast
        gcongr
    _ = X * (40 * ((32 / 40 / 2 : ℝ) ^ 2 * (3 * 32 ^ 2 * 2400) * (1 / 10 ^ 29) +
        (32 / 40 / 2 : ℝ) ^ (2 * 32 + 1) * ((3 * 32 ^ 2 * (17 * 10 ^ 108)) /
          ((2 * 32).factorial : ℝ) * (17 / 10 ^ 20)))) := by ring
    _ ≤ X * (1 / 2 ^ 64) := mul_le_mul_of_nonneg_left gram_remainder_constant_le hX
    _ = X / 2 ^ 64 := by ring

/-- **The published Gram entries with `40` panels, in closed form.** The pairing differs from
`2π` times the rule value by at most `2π` times the node part plus `A A' / 2 ^ 64`. -/
theorem abs_integral_ball_gram_combination_sub_le' {k : ι → ModeKind} {l : ι → ℕ}
    {α : ι → ℝ} (hPa : ∀ a, BasisParameters (k a) (l a) (α a))
    (hr : ∀ a, basisRadialRate 32 (l a) (α a) ≤ 25 / 4) (w : ι → ℝ) {k' : κ → ModeKind}
    {l' : κ → ℕ} {α' : κ → ℝ} (hPa' : ∀ b, BasisParameters (k' b) (l' b) (α' b))
    (hr' : ∀ b, basisRadialRate 32 (l' b) (α' b) ≤ 25 / 4) (w' : κ → ℝ) (y e : ℕ → Fin 32 → ℝ)
    (hy : ∀ p < 40, ∀ i, |gramRadialFunction publishedCompensation (combinationFrame k l α w)
      (combinationFrame k' l' α' w') (radialRule.panelNode 0 32 40 p i) - y p i| ≤ e p i) :
    |(∫ x in ball (0 : ℝ^3) 32,
      ⟪publishedCompensation.cartesianOperator x (∑ a, w a • besselBasis 32 (k a) (l a) (α a) x),
        publishedCompensation.cartesianOperator x
          (∑ b, w' b • besselBasis 32 (k' b) (l' b) (α' b) x)⟫) -
        2 * π * ballQuadratureValue radialRule 32 40 y| ≤
      2 * π * (∑ p ∈ range 40, 32 / 40 / 2 * ∑ i, |(radialRule.weight i : ℝ)| * e p i +
        gramAmplitude k l α w * gramAmplitude k' l' α' w' / 2 ^ 64) :=
  (abs_integral_ball_gram_combination_sub_le hPa hr w hPa' hr' w' y e hy).trans
    (mul_le_mul_of_nonneg_left (ballQuadratureError_gram_le (mul_nonneg
      (gramAmplitude_nonneg _ _ _ _) (gramAmplitude_nonneg _ _ _ _)) e) (by positivity))

/-! ### The odd and even sectors -/

/-- The amplitude of the odd combination `oddBasisCombination w α`. -/
def oddGramAmplitude (w α : Fin 1260 → ℝ) : ℝ :=
  gramAmplitude (fun i ↦ (oddMode i).kind) (fun i ↦ (oddMode i).degree) α w

/-- The amplitude of the even combination `evenBasisCombination w α`. -/
def evenGramAmplitude (w α : Fin 1257 → ℝ) : ℝ :=
  gramAmplitude (fun i ↦ (evenMode i).kind) (fun i ↦ (evenMode i).degree) α w

/-- **The published Gram entries of odd combinations with `40` panels, in closed form**: the
remainder of the rule is at most `2π A A' / 2 ^ 64`. -/
theorem abs_integral_ball_gram_oddCombination_sub_le' {α : Fin 1260 → ℝ}
    (hPa : ∀ i, BasisParameters (oddMode i).kind (oddMode i).degree (α i))
    (hr : ∀ i, basisRadialRate 32 (oddMode i).degree (α i) ≤ 25 / 4) (w w' : Fin 1260 → ℝ)
    (y e : ℕ → Fin 32 → ℝ)
    (hy : ∀ p < 40, ∀ i, |gramRadialFunction publishedCompensation (oddCombinationFrame w α)
      (oddCombinationFrame w' α) (radialRule.panelNode 0 32 40 p i) - y p i| ≤ e p i) :
    |(∫ x in ball (0 : ℝ^3) 32,
      ⟪publishedCompensation.cartesianOperator x (oddBasisCombination w α x),
        publishedCompensation.cartesianOperator x (oddBasisCombination w' α x)⟫) -
        2 * π * ballQuadratureValue radialRule 32 40 y| ≤
      2 * π * (∑ p ∈ range 40, 32 / 40 / 2 * ∑ i, |(radialRule.weight i : ℝ)| * e p i +
        oddGramAmplitude w α * oddGramAmplitude w' α / 2 ^ 64) :=
  abs_integral_ball_gram_combination_sub_le' hPa hr w hPa hr w' y e hy

/-- **The published Gram entries of even combinations with `40` panels, in closed form.** -/
theorem abs_integral_ball_gram_evenCombination_sub_le' {α : Fin 1257 → ℝ}
    (hPa : ∀ i, BasisParameters (evenMode i).kind (evenMode i).degree (α i))
    (hr : ∀ i, basisRadialRate 32 (evenMode i).degree (α i) ≤ 25 / 4) (w w' : Fin 1257 → ℝ)
    (y e : ℕ → Fin 32 → ℝ)
    (hy : ∀ p < 40, ∀ i, |gramRadialFunction publishedCompensation (evenCombinationFrame w α)
      (evenCombinationFrame w' α) (radialRule.panelNode 0 32 40 p i) - y p i| ≤ e p i) :
    |(∫ x in ball (0 : ℝ^3) 32,
      ⟪publishedCompensation.cartesianOperator x (evenBasisCombination w α x),
        publishedCompensation.cartesianOperator x (evenBasisCombination w' α x)⟫) -
        2 * π * ballQuadratureValue radialRule 32 40 y| ≤
      2 * π * (∑ p ∈ range 40, 32 / 40 / 2 * ∑ i, |(radialRule.weight i : ℝ)| * e p i +
        evenGramAmplitude w α * evenGramAmplitude w' α / 2 ^ 64) :=
  abs_integral_ball_gram_combination_sub_le' hPa hr w hPa hr w' y e hy

end NavierStokes.Nonuniqueness.Ball
