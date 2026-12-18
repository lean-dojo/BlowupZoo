/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import NavierStokes.Profiles.Axis.Coefficients.Operators

/-!
# The natural-axis resolvent from factorial decay of radial shifts

The linear part of the contraction in Proposition B.2 is `1 + Q` with `Q = (1/2) J₂ Mχ`, where
`J₂` is the regular radial inverse of Lemma B.1 and `Mχ` is multiplication by the cutoff. Each
application of `Q` raises the vanishing degree by one and gains the divisor `(α + 1)(α + 2)` of
(B.5), so the powers of `Q` obey a factorial bound. The inverse is then the norm-convergent
alternating series, and no small-operator-norm hypothesis is used. The generic operator
lemmas separate this analytic step from the radial estimate.

## Main definitions

* `factorialMajorant`: the majorant produced by `k` applications of the radial inverse.
* `alternatingResolvent`: the alternating series `∑ (-Q)^k`.
* `IsAxisLinearOperator`: the jet identity of `(1/2) J₂ Mχ`.
* `naturalOperator`, `naturalResolvent`: the operator `Q` of the natural angular equation and
  the inverse of `1 + Q`.

## Main results

* `pow_bound_of_filtration`: a factorial bound for powers of a filtration-raising operator.
* `alternatingResolvent_equation`: the alternating series solves `x = y + Q y`.
* `axisLinearOperator_pow_bound`: operators of the form `(1/2) J₂ Mχ` have factorial-decaying
  powers.
* `naturalResolvent_equation`: the natural resolvent inverts `1 + Q`.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Proposition B.2: the factorial bound for the powers of `T = J₂χ/2` and the inverse
  `∑ (−T)^k` of `1 + T`.
-/

public section

noncomputable section

namespace NavierStokes.AxisResolvent

open scoped BigOperators Topology
open Filter

attribute [local instance] AxisOperators.axisOperatorNormedAddCommGroup

private local instance (I : AxisCoefficientSpace.Window) (ε : ℝ) :
    NormedAddCommGroup (AxisCoefficientSpace.AxisSpace I ε) := inferInstance
private local instance (I : AxisCoefficientSpace.Window) (ε : ℝ) :
    NormedSpace ℝ (AxisCoefficientSpace.AxisSpace I ε) := inferInstance

/-- The majorant produced by `k` applications of the regular radial inverse. -/
def factorialMajorant (K : ℝ) (k : ℕ) : ℝ :=
  K ^ k / ((k.factorial : ℝ) * ((k + 1).factorial : ℝ))

/-- The factorial majorant is nonnegative for `K ≥ 0`. -/
private theorem factorialMajorant_nonneg {K : ℝ} (hK : 0 ≤ K) (k : ℕ) :
    0 ≤ factorialMajorant K k := by cas

/-- The factorial majorant is summable, by comparison with the exponential series `K^k/k!`. -/
private theorem summable_factorialMajorant {K : ℝ} (hK : 0 ≤ K) :
    Summable (factorialMajorant K) := by
  apply Summable.of_norm_bounded (Real.summable_pow_div_factorial K)
  intro k
  rw [Real.norm_eq_abs, abs_of_nonneg (factorialMajorant_nonneg hK k)]
  have hk : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hk1 : (1 : ℝ) ≤ ((k + 1).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos (k + 1)
  apply div_le_div_of_nonneg_left (pow_nonneg hK k) hk
  nlinarith

/-- The factorial majorant starts at one. -/
@[simp] private theorem factorialMajorant_zero (K : ℝ) : factorialMajorant K 0 = 1 := by
  norm_num [factorialMajorant]

/-- Each step of the factorial majorant gains the factor `K/((k + 1)(k + 2))`, the divisor of `J₂`
in (B.5). -/
private theorem factorialMajorant_succ (K : ℝ) (k : ℕ) :
    factorialMajorant K (k + 1) =
      (K / (((k : ℝ) + 1) * ((k : ℝ) + 2))) * factorialMajorant K k := by
  have hf : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  have h₁ : (k : ℝ) + 1 ≠ 0 := by positivity
  have h₂ : (k : ℝ) + 2 ≠ 0 := by positivity
  simp only [factorialMajorant, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one, pow_succ]
  field_simp ; ring

section RadialJets

open AxisWeightEstimates

/-- All parameter jets below a prescribed radial degree vanish. -/
def JetVanishesBelow (f : ℕ → ℕ → ℝ) (k : ℕ) : Prop :=
  ∀ n, n < k → ∀ m, f n m = 0

/-- A product of radial jets vanishes below degree `k` when its right factor does. -/
private theorem jetProduct_vanishesBelow_right (f g : ℕ → ℕ → ℝ) (k : ℕ)
    (hg : JetVanishesBelow g k) : JetVanishesBelow (jetProduct f g) k := by
  intro n hn m
  unfold jetProduct
  apply Finset.sum_eq_zero
  intro ij hij
  apply Finset.sum_eq_zero
  intro kl _
  have hij' := Finset.mem_antidiagonal.mp hij
  rw [hg ij.2 (by omega) kl.2, mul_zero]

/-- A radial inverse has a better norm bound on profiles whose first `k`
radial coefficients vanish. This is the source of the two factorials. -/
private theorem regularInverseJet_bound_on_order {ε F : ℝ} (hε : 0 < ε) (hF : 0 ≤ F)
    (f : ℕ → ℕ → ℝ) (k : ℕ) (hz : JetVanishesBelow f k)
    (hf : ∀ n m, |f n m| ≤ F * weight ε n m) (n m : ℕ) :
    |regularInverseJet 2 f n m| ≤
      (80 / radialDivisor 2 k) * F * weight ε n m := by
  have hd : 0 < radialDivisor 2 k := radialDivisor_pos (by norm_num) k
  cases n with
  | zero =>
      simp only [regularInverseJet, abs_zero]
      exact mul_nonneg (mul_nonneg (div_nonneg (by norm_num) hd.le) hF)
        (weight_pos hε 0 m).le
  | succ n =>
      by_cases hn : n < k
      · simp only [regularInverseJet, hz n hn m, zero_div, abs_zero]
        exact mul_nonneg (mul_nonneg (div_nonneg (by norm_num) hd.le) hF)
          (weight_pos hε (n + 1) m).le
      · have hkn : k ≤ n := by omega
        rw [regularInverseJet, abs_div,
          abs_of_pos (radialDivisor_pos (by norm_num : 1 ≤ 2) n)]
        calc
          |f n m| / radialDivisor 2 n ≤ |f n m| / radialDivisor 2 k :=
            div_le_div_of_nonneg_left (abs_nonneg _) hd (by
              have hkn' : (k : ℝ) ≤ n := by exact_mod_cast hkn
              unfold radialDivisor
              norm_num
              gcongr)
          _ ≤ (F * weight ε n m) / radialDivisor 2 k :=
            div_le_div_of_nonneg_right (hf n m) hd.le
          _ ≤ (F * (80 * weight ε (n + 1) m)) / radialDivisor 2 k :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left (weight_radial_shift hε n m) hF) hd.le
          _ = _ := by ring

end RadialJets

/-- The alternating series itself, as an element of the ambient Banach ring. -/
@[expose] def alternatingResolvent {R : Type*} [NormedRing R] (Q : R) : R := ∑' k : ℕ, (-Q) ^ k

section BanachOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Iteration through the radial-degree filtration gives a factorial bound
for the operator powers. No bound less than one is assumed. -/
private theorem pow_bound_of_filtration (Q : E →L[ℝ] E) (P : ℕ → E → Prop)
    {K : ℝ} (hK : 0 ≤ K) (hzero : ∀ x, P 0 x)
    (hstep : ∀ k x, P k x → P (k + 1) (Q x))
    (hbound : ∀ k x, P k x →
      ‖Q x‖ ≤ (K / (((k : ℝ) + 1) * ((k : ℝ) + 2))) * ‖x‖) :
    ∀ k : ℕ, ‖Q ^ k‖ ≤ factorialMajorant K k := by
  have hp : ∀ k x, P k ((Q ^ k) x) ∧
      ‖(Q ^ k) x‖ ≤ factorialMajorant K k * ‖x‖ := by
    intro k
    induction k with
    | zero =>
        intro x
        simpa using And.intro (hzero x) (le_refl ‖x‖)
    | succ k ih =>
        intro x
        rw [pow_succ', _root_.mul_apply_eq_comp]
        refine ⟨hstep k _ (ih x).1, ?_⟩
        calc
          ‖Q ((Q ^ k) x)‖ ≤
              (K / (((k : ℝ) + 1) * ((k : ℝ) + 2))) * ‖(Q ^ k) x‖ :=
            hbound k _ (ih x).1
          _ ≤ (K / (((k : ℝ) + 1) * ((k : ℝ) + 2))) *
              (factorialMajorant K k * ‖x‖) :=
            mul_le_mul_of_nonneg_left (ih x).2 (by positivity)
          _ = factorialMajorant K (k + 1) * ‖x‖ := by
            rw [factorialMajorant_succ]
            ring
  intro k
  exact ContinuousLinearMap.opNorm_le_bound _ (factorialMajorant_nonneg hK k)
    (fun x ↦ (hp k x).2)

/-- The alternating resolvent solves `x = y + Q y` for a bounded operator with factorial power
bounds: the powers of `-Q` are absolutely summable, so the Neumann series inverts `1 + Q`. -/
private theorem alternatingResolvent_equation [CompleteSpace E] (Q : E →L[ℝ] E) {K : ℝ} (hK : 0 ≤ K)
    (hQ : ∀ k : ℕ, ‖Q ^ k‖ ≤ factorialMajorant K k) (x : E) :
    alternatingResolvent Q x + Q (alternatingResolvent Q x) = x := by
  have hs : Summable (fun k : ℕ ↦ (-Q) ^ k) := by
    refine Summable.of_norm (Summable.of_norm_bounded (summable_factorialMajorant hK) fun k ↦ ?_)
    simpa only [norm_norm, norm_neg_pow] using hQ k
  have hinv : (1 + Q) * alternatingResolvent Q = 1 := by
    simpa only [alternatingResolvent, sub_neg_eq_add] using hs.one_sub_mul_tsum_pow
  have h := congrArg (fun T : E →L[ℝ] E ↦ T x) hinv
  simpa only [_root_.mul_apply_eq_comp, _root_.one_apply_eq_self, _root_.add_apply] using h

end BanachOperators

section AxisOperators

open AxisCoefficientSpace AxisWeightEstimates

/-- Radial order in the compatible coefficient space. -/
private def AxisVanishesBelow (I : Window) (ε : ℝ) (A : AxisSpace I ε) (k : ℕ) : Prop :=
  ∀ x : I.interval, JetVanishesBelow (fun n m ↦ jet I (weight ε) A.val n m x) k

/-- The concrete jet identity for `(1/2) J₂ Mχ`. This records the operation,
not any inverse or spectral property. It allows the estimate to be applied to
any compatible construction of the two bounded operators. -/
def IsAxisLinearOperator (I : Window) (ε : ℝ) (χ : AxisSpace I ε)
    (Q : AxisSpace I ε →L[ℝ] AxisSpace I ε) : Prop :=
  ∀ A n m (x : I.interval),
    jet I (weight ε) (Q A).val n m x = (1 / 2 : ℝ) *
      regularInverseJet 2
        (jetProduct (fun i j ↦ jet I (weight ε) χ.val i j x)
          (fun i j ↦ jet I (weight ε) A.val i j x)) n m

/-- The weighted radial estimate: any operator with the stated
`(1/2) J₂ Mχ` coefficients has factorial-decaying powers: it raises the radial vanishing degree
by one and, on elements vanishing below degree `k`, gains the divisor of `J₂` at degree `k`. The
multiplier may even depend on the radial variable; the natural-axis multiplier is a special case. -/
private theorem axisLinearOperator_pow_bound (I : Window) {ε : ℝ} (hε : 0 < ε)
    (χ : AxisSpace I ε) (Q : AxisSpace I ε →L[ℝ] AxisSpace I ε)
    (hQ : IsAxisLinearOperator I ε χ Q) :
    ∀ k : ℕ, ‖Q ^ k‖ ≤ factorialMajorant (2560 * ‖χ‖) k := by
  apply pow_bound_of_filtration Q (fun k A ↦ AxisVanishesBelow I ε A k)
    (by positivity)
  · intro A x n hn
    omega
  · intro k A hA x n hn m
    change jet I (weight ε) (Q A).val n m x = 0
    rw [hQ A n m x]
    cases n with
    | zero => exact mul_eq_zero_of_right _ rfl
    | succ n =>
        change (1 / 2 : ℝ) * (jetProduct _ _ n m / radialDivisor 2 n) = 0
        rw [jetProduct_vanishesBelow_right _ _ k (hA x) n (by omega) m, zero_div, mul_zero]
  · intro k A hA
    have hd : 0 < radialDivisor 2 k := radialDivisor_pos (by norm_num) k
    have hnorm : ‖Q A‖ ≤ (2560 * ‖χ‖ / radialDivisor 2 k) * ‖A‖ := by
      apply norm_le_of_jet_bound I (weight ε) (weight_pos hε) (Q A) (by positivity)
      intro n m x
      let f : ℕ → ℕ → ℝ := fun i j ↦ jet I (weight ε) χ.val i j x
      let g : ℕ → ℕ → ℝ := fun i j ↦ jet I (weight ε) A.val i j x
      have hp : ∀ i j, |jetProduct f g i j| ≤ (64 * ‖χ‖ * ‖A‖) * weight ε i j :=
        jetProduct_bound hε (norm_nonneg χ) (norm_nonneg A) f g
          (fun i j ↦ AxisOperators.inputJet_bound I hε χ i j x)
          (fun i j ↦ AxisOperators.inputJet_bound I hε A i j x)
      have hj := regularInverseJet_bound_on_order hε (show 0 ≤ 64 * ‖χ‖ * ‖A‖ by positivity)
        (jetProduct f g) k (jetProduct_vanishesBelow_right f g k (hA x)) hp n m
      rw [hQ A n m x, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      change (1 / 2 : ℝ) * |regularInverseJet 2 (jetProduct f g) n m| ≤ _
      calc
        (1 / 2 : ℝ) * |regularInverseJet 2 (jetProduct f g) n m| ≤
            (1 / 2 : ℝ) * ((80 / radialDivisor 2 k) * (64 * ‖χ‖ * ‖A‖) * weight ε n m) :=
          mul_le_mul_of_nonneg_left hj (by norm_num)
        _ = _ := by ring
    simpa only [radialDivisor, Nat.cast_ofNat] using hnorm

/-- The exact bounded operator in the natural angular equation. -/
@[expose] def naturalOperator (I : Window) {ε : ℝ} (hε : 0 < ε) (χ : AxisSpace I ε) :
    AxisSpace I ε →L[ℝ] AxisSpace I ε :=
  (1 / 2 : ℝ) • ((AxisOperators.regularInverse I hε 2 (by norm_num)).comp
    (AxisOperators.product I hε χ))

/-- The natural operator is an axis linear operator. -/
private theorem naturalOperator_isAxisLinearOperator (I : Window) {ε : ℝ} (hε : 0 < ε)
    (χ : AxisSpace I ε) : IsAxisLinearOperator I ε χ (naturalOperator I hε χ) := by
  intro A n m x
  simp only [naturalOperator, _root_.smul_apply, ContinuousLinearMap.comp_apply,
    Submodule.coe_smul, jet_smul]
  cases n with
  | zero =>
      have hz := AxisOperators.jet_regularInverse_zero I hε 2 (by norm_num)
        (AxisOperators.product I hε χ A) m x.property
      dsimp only [AxisOperators.inputJet] at hz
      rw [hz]
      rfl
  | succ n =>
      have hs := AxisOperators.jet_regularInverse_succ I hε 2 (by norm_num)
        (AxisOperators.product I hε χ A) n m x.property
      have hp := AxisOperators.jet_product I hε χ A n m x.property
      dsimp only [AxisOperators.inputJet] at hs hp
      rw [hs, hp]
      rfl

/-- The linear resolvent used in the nonlinear natural-axis contraction. -/
@[expose] def naturalResolvent (I : Window) {ε : ℝ} (hε : 0 < ε) (χ : AxisSpace I ε) :
    AxisSpace I ε →L[ℝ] AxisSpace I ε :=
  letI : NormedRing (AxisSpace I ε →L[ℝ] AxisSpace I ε) :=
    ContinuousLinearMap.toNormedRing (𝕜 := ℝ) (E := AxisSpace I ε)
  alternatingResolvent (naturalOperator I hε χ)

/-- The natural resolvent inverts `1 + Q` for the natural operator `Q`. -/
theorem naturalResolvent_equation (I : Window) {ε : ℝ} (hε : 0 < ε)
    (χ A : AxisSpace I ε) :
    naturalResolvent I hε χ A + naturalOperator I hε χ (naturalResolvent I hε χ A) = A := by
  exact alternatingResolvent_equation _ (by positivity)
    (axisLinearOperator_pow_bound I hε χ _ (naturalOperator_isAxisLinearOperator I hε χ)) A

end AxisOperators

end NavierStokes.AxisResolvent

end
