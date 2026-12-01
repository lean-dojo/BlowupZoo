/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/TerminalMeanSpatialWordProduct.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Endpoint.PhysicalJetEstimates

/-!
# The product rule for the label derivatives of a coefficient times a field

The label derivative of a product `C v` along a word `w` of directions is a sum over the `2^|w|`
ways to give each letter to `C` or `v`. `TorusEuler.terminalMeanWordProduct_norm_le`: if
`ℓ^|q| ‖C q‖ ≤ K` and `ℓ^|q| ‖v q‖ ≤ V` for all words `q` not longer than `w`, then `ℓ^|w|` times
the norm of the product word of `w` is at most `2^(|w|+1) K V`. The norms are half-Hölder norms,
with `‖C v‖ ≤ 2 ‖C‖ ‖v‖`, and no derivative is lost. `Euler.Torus.Terminal.MeanTimeBounds` applies
it to time derivatives.

## Motivation

In Section 2 of the auxiliary note on terminal smoothness, the equation for the time derivative
of order `l + 1` of the label velocity of the mean has on its right side products of time
derivatives of the coefficients and of the velocity; in Lean they are `(∂ₜⁱ Ω) ∂ₜˡ⁻ⁱ v` and
`(∂ₜⁱ K) ∂ₜˡ⁺¹⁻ⁱ v`. The inverse at every spatial order (Lemma D.3 of the paper) needs the label
derivatives of these products and their size in the weighted Hölder norms. This module supplies
both: the ordered Leibniz words of a product and their bound, which is the product estimate
(D.4) of Lemma D.1 in its Hölder form. It serves the auxiliary theorem on terminal smoothness,
through equation (2.3) of the note.

## The idea

Label derivatives are indexed by words: lists of directions, the first letter being the
outermost derivative. A derivative of a product `C v` along a word `w` is the sum, over the
`2 ^ |w|` ways to give each letter of `w` to `C` or to `v`, of the product of the two resulting
derivatives. With the weight `ℓ ^ |w| = ℓ ^ |r| ℓ ^ |s|` for a splitting into `r` and `s`, and
the inequality `‖C v‖ ≤ 2 ‖C‖ ‖v‖` in the half-Hölder space, each term costs twice the product
of the weighted bounds of the factors. So the weighted derivative of the product is at most
`2 ^ (|w| + 1)` times that product. No derivative is lost.

## Main results

* **definition** `TorusEuler.terminalMeanWordProduct`: for families `C` of coefficients and `v` of
  fields indexed by words, the word `w` of the product: the term `(C []) (v w)` without a
  derivative on the coefficient, plus the terms of `TorusEuler.endpointMixedCorrection` with at
  least one.
* **lemma** `TorusEuler.terminalMeanWordProduct_spatialDerivative`: if `C (i :: q)` is the
  derivative of `C q` and `v (i :: q)` that of `v q` in the direction `u i`, for all words `q` of
  length less than `N`, then the product word of `i :: w` is the derivative in the direction
  `u i` of the product word of `w`, for `w` of length less than `N`.
* **lemma** `TorusEuler.terminalMeanWordProduct_norm_le`: if `ℓ ^ |q| ‖C q‖ ≤ K` and
  `ℓ ^ |q| ‖v q‖ ≤ V` for all words `q` not longer than `w`, with `ℓ`, `K`, `V` nonnegative, then
  `ℓ ^ |w| ‖product word of w‖ ≤ 2 ^ (|w| + 1) K V`.
* **lemma** `TorusEuler.endpointTorusHasSpatialDerivative.finset_sum`, with
  `TorusEuler.endpointTorusHasSpatialDerivative.add`,
  `TorusEuler.endpointTorusHasSpatialDerivative.sub` and
  `TorusEuler.endpointTorusHasSpatialDerivative.nsmul`: the relation between a half-Hölder
  field and its derivative in a direction is preserved by finite sums, differences and
  multiples.

## Relations

The words with a derivative on the coefficient, their count and their derivative come from
`TorusEuler.endpointMixedCorrection`, `TorusEuler.endpointMixedCorrectionPairs_length_add_one`,
`TorusEuler.endpointMixedCorrection_hasSpatialDerivative` and
`TorusEuler.norm_endpointMixedCorrection_le` (`Euler.Torus.Endpoint.SpatialDerivativeHierarchy`),
where they serve the mean equation without time derivatives; the product inequality is
`TorusEuler.HalfHolder.norm_coefficientMul_le` (`Euler.Torus.Endpoint.CoefficientCompatibility`).
Later use: `TorusEuler.terminalMeanProductWords_timeJet_bound` and
`TorusEuler.terminalMeanWords_timeJet_bound` apply the definition and the two lemmas to the
time derivatives of the coefficients and of the label velocity.

## What stays open

Nothing of interest. The module is about products at one time; the time derivatives and the
Leibniz rule in time are in `TorusEuler.terminalMeanProductWords_timeJet_bound`. The constant
`2 ^ (|w| + 1)` is not optimized.
-/

@[expose] public section

open Set
open scoped ContDiff

namespace TorusEuler

noncomputable section

local notation "A" => UnitAddTorus (Fin 3)
local notation "W" => HalfHolder A Vec3
local notation "K½" => HalfHolder A (Vec3 →L[ℝ] Vec3)

section LinearOperations

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {u : Vec3} {f df g dg : HalfHolder A E}

/-- If `df` and `dg` are the derivatives of the half-Hölder fields `f` and `g` in the direction
`u`, then `df + dg` is the derivative of `f + g` in that direction. -/
theorem endpointTorusHasSpatialDerivative.add
    (hf : endpointTorusHasSpatialDerivative u f df) (hg : endpointTorusHasSpatialDerivative u g dg) :
    endpointTorusHasSpatialDerivative u (f + g) (df + dg) := by
  intro a s
  simpa only [map_add, Pi.add_def] using (hf a s).add (hg a s)

/-- If `df` and `dg` are the derivatives of the half-Hölder fields `f` and `g` in the direction
`u`, then `df - dg` is the derivative of `f - g` in that direction. -/
theorem endpointTorusHasSpatialDerivative.sub
    (hf : endpointTorusHasSpatialDerivative u f df) (hg : endpointTorusHasSpatialDerivative u g dg) :
    endpointTorusHasSpatialDerivative u (f - g) (df - dg) := by
  intro a s
  simpa only [map_sub, Pi.sub_def] using (hf a s).sub (hg a s)

/-- If `df` is the derivative of the half-Hölder field `f` in the direction `u`, then `c • df` is
the derivative of `c • f` in that direction, for every natural number `c`. -/
theorem endpointTorusHasSpatialDerivative.nsmul (c : ℕ)
    (h : endpointTorusHasSpatialDerivative u f df) :
    endpointTorusHasSpatialDerivative u (c • f) (c • df) := by
  intro a s
  simpa only [map_nsmul] using (h a s).fun_const_smul c

/-- If `df i` is the derivative of the half-Hölder field `f i` in the direction `u` for every
index `i` of a finite set, then the sum of the `df i` is the derivative of the sum of the `f i`
in that direction. -/
theorem endpointTorusHasSpatialDerivative.finset_sum {ι : Type*} (s : Finset ι)
    (f df : ι → HalfHolder A E) (h : ∀ i ∈ s, endpointTorusHasSpatialDerivative u (f i) (df i)) :
    endpointTorusHasSpatialDerivative u (∑ i ∈ s, f i) (∑ i ∈ s, df i) := by
  intro a t
  simpa only [map_sum] using HasDerivAt.fun_sum (u := s) (fun i hi => h i hi a t)

end LinearOperations

/-- The full product rule includes the term with the undifferentiated
coefficient and all the terms with positive coefficient order. In detail: for families `C` of
half-Hölder coefficients and `v` of half-Hölder fields indexed by words of directions, the word
`w` of the product is `(C []) (v w)` plus `endpointMixedCorrection C v w`, the sum of the terms
`(C r) (v s)` over the ordered splittings of `w` into `r` and `s` with `r` not empty. When `C q`
and `v q` are the derivatives along `q` of a coefficient and of a field, this is the derivative
along `w` of their product (`terminalMeanWordProduct_spatialDerivative`). -/
def terminalMeanWordProduct {I : Type*} (C : List I → K½) (v : List I → W) (w : List I) : W :=
  (C []).coefficientMul (v w) + endpointMixedCorrection C v w

/-- The product word of the empty word is the product `(C []) (v [])` itself. -/
@[simp] theorem terminalMeanWordProduct_nil {I : Type*} (C : List I → K½) (v : List I → W) :
    terminalMeanWordProduct C v [] = (C []).coefficientMul (v []) := by
  simp [terminalMeanWordProduct, endpointMixedCorrection, endpointMixedCorrectionPairs]

/-- The product words are genuine spatial derivatives of the same
coefficient times velocity, with their original multiplicities. In detail: let `C` and `v` be
families of half-Hölder coefficients and fields such that `C (i :: q)` is the derivative of
`C q` and `v (i :: q)` the derivative of `v q` in the direction `u i`, for all words `q` of
length less than `N`. Then for every word `w` of length less than `N`, the product word of
`i :: w` is the derivative in the direction `u i` of the product word of `w`. The estimates for
the time derivatives of the mean use this to identify the label derivatives of the products in
the differentiated equation (`terminalMeanWords_timeJet_bound`). The proof differentiates the
term without a derivative on the coefficient by the product rule and the other terms by
`endpointMixedCorrection_hasSpatialDerivative`, and matches the result with the terms of
`i :: w`. -/
theorem terminalMeanWordProduct_spatialDerivative {I : Type*} {N : ℕ} (u : I → Vec3)
    (C : List I → K½) (v : List I → W)
    (hC : ∀ i q, q.length < N → endpointTorusHasSpatialDerivative (u i) (C q) (C (i :: q)))
    (hv : ∀ i q, q.length < N → endpointTorusHasSpatialDerivative (u i) (v q) (v (i :: q)))
    (i : I) (w : List I) (hw : w.length < N) :
    endpointTorusHasSpatialDerivative (u i) (terminalMeanWordProduct C v w)
      (terminalMeanWordProduct C v (i :: w)) := by
  let d := ((endpointMixedCorrectionPairs w).map fun p =>
    (C (i :: p.1)).coefficientMul (v p.2) + (C p.1).coefficientMul (v (i :: p.2))).sum
  have hCorrection : endpointTorusHasSpatialDerivative (u i) (endpointMixedCorrection C v w) d :=
    endpointMixedCorrection_hasSpatialDerivative C v u i w
      (fun q hq => hC i q (hq.trans_lt hw)) (fun q hq => hv i q (hq.trans hw))
  have hRow : endpointMixedCorrection C v (i :: w) = (C [i]).coefficientMul (v w) + d :=
    endpointMixedCorrectionPairs_sum_cons i w fun p => (C p.1).coefficientMul (v p.2)
  intro a s
  have h₀ : ([] : List I).length < N := Nat.zero_lt_of_lt hw
  have hProd := (hC i [] h₀ a s).clm_apply (hv i w hw a s)
  rw [terminalMeanWordProduct, terminalMeanWordProduct, hRow]
  simp only [map_add, HalfHolder.eval_coefficientMul]
  convert hProd.add (hCorrection a s) using 1
  abel

/-- The scaled product estimate charges one factor of two for the
half-Hölder multiplication and one term for each binary Leibniz choice. In detail: let `ℓ`, `K`
and `V` be nonnegative. If `ℓ ^ q.length * ‖C q‖ ≤ K` and `ℓ ^ q.length * ‖v q‖ ≤ V` for all words
`q` that are not longer than `w`, then the product word of `w` satisfies
`ℓ ^ w.length * ‖terminalMeanWordProduct C v w‖ ≤ 2 ^ (w.length + 1) * K * V`. This is the
product estimate (D.4) of the paper in the weighted Hölder norm, for one word; no derivative is
lost. `terminalMeanProductWords_timeJet_bound` and `terminalMeanWords_timeJet_bound` use it for
each term of the Leibniz rule in time. The proof bounds each of the `2 ^ w.length` terms by
`2 * K * V`, splitting the weight between the two factors. -/
theorem terminalMeanWordProduct_norm_le {I : Type*} (C : List I → K½) (v : List I → W) (w : List I)
    {ℓ K V : ℝ} (hℓ : 0 ≤ ℓ) (hK : 0 ≤ K) (hV : 0 ≤ V)
    (hC : ∀ q : List I, q.length ≤ w.length → ℓ ^ q.length * ‖C q‖ ≤ K)
    (hv : ∀ q : List I, q.length ≤ w.length → ℓ ^ q.length * ‖v q‖ ≤ V) :
    ℓ ^ w.length * ‖terminalMeanWordProduct C v w‖ ≤ (2 : ℝ) ^ (w.length + 1) * K * V := by
  let b := 2 * (K * V)
  have hb : 0 ≤ b := by dsimp only [b]; positivity
  have hPair (r s : List I) (h : r.length + s.length = w.length) :
      ℓ ^ w.length * (2 * ‖C r‖ * ‖v s‖) ≤ b := by
    calc
      _ = 2 * ((ℓ ^ r.length * ‖C r‖) * (ℓ ^ s.length * ‖v s‖)) := by
        rw [← h, pow_add]
        ring
      _ ≤ b := mul_le_mul_of_nonneg_left
        (mul_le_mul (hC r (by omega)) (hv s (by omega)) (by positivity) hK) zero_le_two
  have hScaledCorrection :
      ℓ ^ w.length * ‖endpointMixedCorrection C v w‖ ≤ ((endpointMixedCorrectionPairs w).length : ℝ) * b :=
    calc
      _ ≤ ℓ ^ w.length * ((endpointMixedCorrectionPairs w).map fun p => 2 * ‖C p.1‖ * ‖v p.2‖).sum :=
        mul_le_mul_of_nonneg_left (norm_endpointMixedCorrection_le C v w) (pow_nonneg hℓ _)
      _ ≤ ((endpointMixedCorrectionPairs w).map fun _ => b).sum := by
        rw [← List.sum_map_mul_left]
        exact List.sum_le_sum (fun p hp => hPair p.1 p.2 (endpointMixedCorrectionPairs_mem hp).2.1)
      _ = _ := by rw [List.map_const', List.sum_replicate, nsmul_eq_mul]
  have hCount : ((endpointMixedCorrectionPairs w).length : ℝ) + 1 = (2 : ℝ) ^ w.length := by
    exact_mod_cast endpointMixedCorrectionPairs_length_add_one w
  have hC0 : ‖(C []).coefficientMul (v w)‖ ≤ 2 * ‖C []‖ * ‖v w‖ :=
    (C []).coefficientMul.le_of_opNorm_le (HalfHolder.norm_coefficientMul_le _) _
  calc
    _ ≤ ℓ ^ w.length * (‖(C []).coefficientMul (v w)‖ + ‖endpointMixedCorrection C v w‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_nonneg hℓ _)
    _ ≤ b + ((endpointMixedCorrectionPairs w).length : ℝ) * b := by
      rw [mul_add]
      exact add_le_add ((mul_le_mul_of_nonneg_left hC0 (pow_nonneg hℓ _)).trans
        (hPair [] w (by simp))) hScaledCorrection
    _ = (2 : ℝ) ^ (w.length + 1) * K * V := by
      rw [pow_succ, ← hCount]
      dsimp only [b]
      ring

end

end TorusEuler
