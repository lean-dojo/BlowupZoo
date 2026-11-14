/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Parameters.Sobolev.Summation.CostMonotone
public import Euler.Packets.Coefficients.JetPressureBounds

/-!
# Monotonicity and polynomial forms of the coefficient costs

The coefficient amplitude `sobolevCoefficientAmplitude ι q R C` and the jet costs `productCost`,
`pressureCost` are monotone in their size parameters, so a bound on the coefficient data at a parent
scale bounds every child. They are also evaluations of explicit real polynomials
(`coefficientPolynomial`, `productPolynomial`, `pressurePolynomial`), which lets the scale
bookkeeping treat them as polynomial majorants in a single size variable.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Sections 3.1 and 3.2.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.1, 1.2 and 13.1.
-/

public section

noncomputable section

namespace Euler.ParameterWordGevrey

open Finset

/-- The Sobolev coefficient amplitude is monotone jointly in the radius and the amplitude:
`R ≤ S`, `C ≤ D` with `R, C ≥ 0` give `amp(q, R, C) ≤ amp(q, S, D)`. -/
theorem sobolevCoefficientAmplitude_mono_all {ι : Type*} [Fintype ι]
    (q : ℕ) {R C S D : ℝ} (hR : 0 ≤ R) (hC : 0 ≤ C) (hRS : R ≤ S) (hCD : C ≤ D) :
    sobolevCoefficientAmplitude ι q R C ≤ sobolevCoefficientAmplitude ι q S D := by
  have hD : 0 ≤ D := hC.trans hCD
  have hr := sobolevCoefficientRadius_nonneg (ι := ι) R hR
  have hrs : sobolevCoefficientRadius ι R ≤ sobolevCoefficientRadius ι S := by
    unfold sobolevCoefficientRadius
    gcongr
  unfold sobolevCoefficientAmplitude
  apply mul_le_mul
  · gcongr
  · apply sum_le_sum
    intro k _
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr hrs k) (sq_nonneg _)
  · exact sum_nonneg (fun k _ ↦ mul_nonneg (pow_nonneg hr k) (sq_nonneg _))
  · positivity

/-- The polynomial `2^q · C · Σ_{k ≤ q} (16R)^k (k!)²` in the polynomial parameters `R`, `C`. For
four directions it evaluates to the Sobolev coefficient amplitude. -/
@[expose] def coefficientPolynomial (q : ℕ) (R C : Polynomial ℝ) : Polynomial ℝ :=
  (2 : Polynomial ℝ)^q*C*∑ k ∈ range (q+1), (16*R)^k*Polynomial.C ((k.factorial : ℝ)^2)

/-- Evaluating `coefficientPolynomial q R C` at `x` gives
`sobolevCoefficientAmplitude (Fin 4) q (R x) (C x)`. -/
theorem coefficientPolynomial_eval (q : ℕ) (R C : Polynomial ℝ) (x : ℝ) :
    (coefficientPolynomial q R C).eval x =
      sobolevCoefficientAmplitude (Fin 4) q (R.eval x) (C.eval x) := by
  simp only [coefficientPolynomial,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_ofNat,
    Polynomial.eval_finsetSum, Polynomial.eval_C, sobolevCoefficientAmplitude,
        sobolevCoefficientRadius,
    Fintype.card_fin,Nat.cast_ofNat,max_eq_right (by norm_num : (1 : ℝ) ≤ 4)]
  congr 2
  funext k
  rw [show 16*R.eval x=4*(4*R.eval x) by ring]

end Euler.ParameterWordGevrey

namespace Euler.CoefficientJetPressureBounds

/-- `productCost B q` is monotone in `B`. -/
private theorem productCost_mono {B C : ℝ} (hBC : B ≤ C) (q : ℕ) :
    productCost B q ≤ productCost C q := by
  induction q with
  | zero => exact hBC
  | succ q ih =>
      simp only [productCost]
      gcongr

/-- `pressureCost c B q` grows with `c⁻¹` and with `B`: for `c, d > 0`, `B ≥ 0`, `c⁻¹ ≤ d⁻¹` and
`B ≤ C` it is at most `pressureCost d C q`. -/
theorem pressureCost_mono {c d B C : ℝ} (hc : 0 < c) (hd : 0 < d) (hB : 0 ≤ B)
    (hci : c⁻¹ ≤ d⁻¹) (hBC : B ≤ C) (q : ℕ) : pressureCost c B q ≤ pressureCost d C q := by
  have hC : 0 ≤ C := hB.trans hBC
  induction q with
  | zero => exact hci
  | succ q ih =>
      have hp := productCost_nonneg B hB q
      have hP := productCost_nonneg C hC q
      have hv := pressureCost_nonneg c B hc hB q
      have hV := pressureCost_nonneg d C hd hC q
      have hb := productCost_mono hBC q
      simp only [pressureCost]
      gcongr

/-- The polynomial version of `productCost`, with the bound `B` a polynomial. -/
@[expose] def productPolynomial (B : Polynomial ℝ) : ℕ → Polynomial ℝ
  | 0 => B
  | q+1 => B+8*productPolynomial B q

/-- The polynomial version of `pressureCost`, with the inverse coercivity `i` and the bound `B`
polynomials. -/
@[expose] def pressurePolynomial (i B : Polynomial ℝ) : ℕ → Polynomial ℝ
  | 0 => i
  | q+1 => i+4*(pressurePolynomial i B q*(1+productPolynomial B q*pressurePolynomial i B q))

/-- `productPolynomial B q` evaluates to `productCost (B x) q`. -/
private theorem productPolynomial_eval (B : Polynomial ℝ) (q : ℕ) (x : ℝ) :
    (productPolynomial B q).eval x=productCost (B.eval x) q := by
  induction q with
  | zero => rfl
  | succ q ih => simp only [productPolynomial,productCost,Polynomial.eval_add,
      Polynomial.eval_mul,Polynomial.eval_ofNat,ih]

/-- `pressurePolynomial i B q` evaluates to `pressureCost (i x)⁻¹ (B x) q`. -/
theorem pressurePolynomial_eval (i B : Polynomial ℝ) (q : ℕ) (x : ℝ) :
    (pressurePolynomial i B q).eval x=pressureCost (i.eval x)⁻¹ (B.eval x) q := by
  induction q with
  | zero => simp only [pressurePolynomial,pressureCost,inv_inv]
  | succ q ih => simp only [pressurePolynomial,pressureCost,Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_one, ih,
          productPolynomial_eval, inv_inv]

end Euler.CoefficientJetPressureBounds
