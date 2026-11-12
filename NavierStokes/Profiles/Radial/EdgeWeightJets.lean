/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Mathlib.Analysis.Normed.Operator.Prod

public import NavierStokes.Analysis.Parametric.Extension.FlatFactor
import Core.Calculus.IteratedDeriv

/-!
# Derivative bounds for polynomially weighted Gaussian edges

The terminal stress at the outer edge of the annulus and the annulus weights use the flat edge
`edge c x` of `FlatCutoff`, divided by a power of `x` and multiplied by a smooth coefficient. Each
derivative of `edge c x / x^j` is the edge times a polynomial in `1/x`, so the first `n` of them
are bounded on `(0, d]` by `C · edge c x / x^N`. Compactness bounds the derivatives of the
coefficient, and the Fréchet product rule gives the same form of bound for all joint derivative
tensors of the product. Every derivative vanishes on the joining hyperplane `x = 0`, so the
weighted coefficient extends smoothly by zero.

## Main definitions

* `weighted`: the edge divided by `x ^ j` times a smooth coefficient.

## Main results

* `edge_div_pow_jets_bound`: the derivatives of `edge c x / x^j` are bounded by
  `C · edge c x / x^N`.
* `edge_mul_iteratedFDeriv_bound`, `edge_smul_iteratedFDeriv_bound_on`: the same bound for all
  joint derivative tensors of the weighted coefficient.
* `edge_div_pow_iteratedFDeriv_zero`: every derivative vanishes at `x = 0`.
-/

public section

noncomputable section

open Set Function Filter Polynomial
open scoped BigOperators ContDiff Topology

namespace NavierStokes.EdgeWeightJets

/-- The sum of the absolute values of the coefficients of a polynomial. -/
noncomputable def coefficientMass (p : ℝ[X]) : ℝ :=
  ∑ i ∈ Finset.range (p.natDegree + 1), |p.coeff i|

/-- The coefficient mass is nonnegative. -/
private theorem coefficientMass_nonneg (p : ℝ[X]) : 0 ≤ coefficientMass p :=
  Finset.sum_nonneg (fun _ _ ↦ abs_nonneg _)

/-- One plus the coefficient masses of the first `n + 1` derivative polynomials of the edge. -/
noncomputable def jetMass (c : ℝ) (p : ℝ[X]) (n : ℕ) : ℝ :=
  1 + ∑ i ∈ Finset.range (n + 1), coefficientMass (FlatCutoff.jetPolynomial c p i)

/-- The sum of the degrees of the first `n + 1` derivative polynomials of the edge. -/
private noncomputable def jetOrder (c : ℝ) (p : ℝ[X]) (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (n + 1), (FlatCutoff.jetPolynomial c p i).natDegree

/-- The jet mass is positive. -/
private theorem jetMass_pos (c : ℝ) (p : ℝ[X]) (n : ℕ) : 0 < jetMass c p n := by
  have hs := Finset.sum_nonneg (s := Finset.range (n + 1))
    (fun i _ ↦ coefficientMass_nonneg (FlatCutoff.jetPolynomial c p i))
  dsimp [jetMass]
  linarith

/-- On `(0, d]` the first `n` derivatives of a polynomially weighted edge are bounded by `C · edge c
x / x^N`. -/
private theorem polynomialEdge_jets_bound {c : ℝ} (hc : 0 < c) (p : ℝ[X]) (n : ℕ)
    {d : ℝ} (hd : 0 < d) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ i ≤ n, ∀ x : ℝ, 0 < x → x ≤ d →
      ‖iteratedFDeriv ℝ i (FlatCutoff.polynomialEdge c p) x‖ ≤
        C * FlatCutoff.edge c x / x ^ N := by
  have jetOrder_bound (c : ℝ) (p : ℝ[X]) {i n : ℕ} (hi : i ≤ n) :
      (FlatCutoff.jetPolynomial c p i).natDegree ≤ jetOrder c p n :=
    Finset.single_le_sum (f := fun k ↦ (FlatCutoff.jetPolynomial c p k).natDegree)
      (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  have jetMass_bound (c : ℝ) (p : ℝ[X]) {i n : ℕ} (hi : i ≤ n) :
      coefficientMass (FlatCutoff.jetPolynomial c p i) ≤ jetMass c p n := by
    have h := Finset.single_le_sum
      (fun j _ ↦ coefficientMass_nonneg (FlatCutoff.jetPolynomial c p j))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
    dsimp [jetMass]
    linarith
  have polynomial_eval_bound (p : ℝ[X]) {x T : ℝ} (hT : 1 ≤ T) (hx : |x| ≤ T) :
      |p.eval x| ≤ coefficientMass p * T ^ p.natDegree := by
    rw [Polynomial.eval_eq_sum_range]
    calc
      _ ≤ ∑ i ∈ Finset.range (p.natDegree + 1), |p.coeff i * x ^ i| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range (p.natDegree + 1), |p.coeff i| * T ^ p.natDegree := by
        apply Finset.sum_le_sum
        intro i hi
        rw [abs_mul, abs_pow]
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        exact (pow_le_pow_left₀ (abs_nonneg x) hx i).trans
          (pow_le_pow_right₀ hT (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
      _ = _ := by rw [← Finset.sum_mul]; rfl
  let M := jetMass c p n
  let N := jetOrder c p n
  refine ⟨M * (d + 1) ^ N, mul_pos (jetMass_pos c p n) (pow_pos (by linarith) _), N, ?_⟩
  intro i hi x hx hxd
  let T := max 1 x⁻¹
  have hT : 1 ≤ T := le_max_left _ _
  have hxi : |x⁻¹| ≤ T := by rw [abs_of_pos (inv_pos.mpr hx)]; exact le_max_right _ _
  have hscale : T ≤ (d + 1) / x := by
    apply max_le
    · apply (le_div_iff₀ hx).2
      linarith
    · apply (le_div_iff₀ hx).2
      rw [inv_mul_cancel₀ hx.ne']
      linarith
  have hpoly : |(FlatCutoff.jetPolynomial c p i).eval x⁻¹| ≤ M * T ^ N :=
    (polynomial_eval_bound _ hT hxi).trans
      (mul_le_mul (jetMass_bound c p hi)
        (pow_le_pow_right₀ hT (jetOrder_bound c p hi))
        (pow_nonneg (zero_le_one.trans hT) _) (jetMass_pos c p n).le)
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,
    FlatCutoff.iteratedDeriv_polynomialEdge hc p i]
  simp only [FlatCutoff.polynomialEdge, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (FlatCutoff.edge_nonneg c x)]
  calc
    _ ≤ (M * T ^ N) * FlatCutoff.edge c x :=
      mul_le_mul_of_nonneg_right hpoly (FlatCutoff.edge_nonneg c x)
    _ ≤ (M * ((d + 1) / x) ^ N) * FlatCutoff.edge c x :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans hT) hscale N)
          (jetMass_pos c p n).le) (FlatCutoff.edge_nonneg c x)
    _ = _ := by rw [div_pow]; ring

/-- The edge divided by `x^j` is the polynomial edge with weight `X^j`. -/
private theorem edge_div_pow_eq_polynomial (c : ℝ) (j : ℕ) :
    (fun x ↦ FlatCutoff.edge c x / x ^ j) =
      FlatCutoff.polynomialEdge c (X ^ j) := by
  rw [← FlatCutoff.polynomialEdge_one c, FlatCutoff.polynomialEdge_div_pow]
  simp only [one_mul]

/-- On `(0, d]` the first `n` derivatives of `edge c x / x^j` are bounded by `C · edge c x / x^N`.
-/
private theorem edge_div_pow_jets_bound {c : ℝ} (hc : 0 < c) (j n : ℕ) {d : ℝ} (hd : 0 < d) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ i ≤ n, ∀ x : ℝ, 0 < x → x ≤ d →
      ‖iteratedFDeriv ℝ i (fun x ↦ FlatCutoff.edge c x / x ^ j) x‖ ≤
        C * FlatCutoff.edge c x / x ^ N := by
  rw [edge_div_pow_eq_polynomial]
  exact polynomialEdge_jets_bound hc (X ^ j) n hd

section Joint

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Composing with the second projection does not increase the derivative norms. -/
private theorem norm_iteratedFDeriv_snd_le {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (n : ℕ) (y : E × ℝ) :
    ‖iteratedFDeriv ℝ n (fun y : E × ℝ ↦ f y.2) y‖ ≤ ‖iteratedFDeriv ℝ n f y.2‖ := by
  let L : E × ℝ →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ E ℝ
  change ‖iteratedFDeriv ℝ n (f ∘ L) y‖ ≤ _
  rw [L.iteratedFDeriv_comp_right hf y (Core.natCast_le_infty n)]
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
  have hprod : (∏ _i : Fin n, ‖L‖) ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) (fun _ _ ↦ ContinuousLinearMap.norm_snd_le _ _
        _)
  exact (mul_le_mul_of_nonneg_left hprod (norm_nonneg (iteratedFDeriv ℝ n f (L y)))).trans_eq
      (mul_one _)

/-- The coefficient `B` multiplied by the weighted edge `edge c x / x^j` in the last coordinate. -/
noncomputable def weighted (c : ℝ) (j : ℕ) (B : E × ℝ → ℝ) (y : E × ℝ) : ℝ :=
  (FlatCutoff.edge c y.2 / y.2 ^ j) * B y

/-- The weighted coefficient is smooth. -/
theorem weighted_contDiff {c : ℝ} (hc : 0 < c) (j : ℕ) {B : E × ℝ → ℝ}
    (hB : ContDiff ℝ ∞ B) : ContDiff ℝ ∞ (weighted c j B) :=
  ((FlatCutoff.edge_div_pow_contDiff hc j).comp contDiff_snd).mul hB

/-- Every derivative of `edge c x / x^j` vanishes at `x = 0`. -/
theorem edge_div_pow_iteratedFDeriv_zero {c : ℝ} (hc : 0 < c) (j n : ℕ) :
    iteratedFDeriv ℝ n (fun x ↦ FlatCutoff.edge c x / x ^ j) 0 = 0 := by
  apply norm_eq_zero.mp
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, edge_div_pow_eq_polynomial,
    FlatCutoff.iteratedDeriv_polynomialEdge hc (X ^ j) n, FlatCutoff.polynomialEdge_zero, norm_zero]

end Joint

section VectorCoefficients

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A coefficient smooth on an open set containing `S × [0, d]`, with `S` compact, has uniformly
bounded derivatives through order `n` there. -/
private theorem compact_coefficient_jets_on {B : E × ℝ → F} {V : Set (E × ℝ)}
    (hV : IsOpen V) (hB : ContDiffOn ℝ ∞ B V) {S : Set E} (hS : IsCompact S)
    (n : ℕ) (d : ℝ) (hSV : S ×ˢ Icc (0 : ℝ) d ⊆ V) :
    ∃ C : ℝ, 0 < C ∧ ∀ i ≤ n, ∀ p ∈ S, ∀ x ∈ Icc (0 : ℝ) d,
      ‖iteratedFDeriv ℝ i B (p, x)‖ ≤ C := by
  have hb : ∀ i : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ S ×ˢ Icc (0 : ℝ) d,
      ‖iteratedFDeriv ℝ i B y‖ ≤ C := by
    intro i
    have hcont : ContinuousOn (iteratedFDeriv ℝ i B) V := by
      intro y hy
      have hi : ContDiffAt ℝ ∞ (iteratedFDeriv ℝ i B) y :=
        (hB.contDiffAt (hV.mem_nhds hy)).iteratedFDeriv_right
          (WithTop.coe_le_coe.mpr le_top)
      exact hi.continuousAt.continuousWithinAt
    obtain ⟨C, hC⟩ := (hS.prod isCompact_Icc).exists_bound_of_continuousOn (hcont.mono hSV)
    exact ⟨max C 0, le_max_right _ _, fun y hy ↦ (hC y hy).trans (le_max_left _ _)⟩
  choose C hC hbound using hb
  refine ⟨1 + ∑ i ∈ Finset.range (n + 1), C i, ?_, ?_⟩
  · have hs := Finset.sum_nonneg (s := Finset.range (n + 1)) (fun i _ ↦ hC i)
    linarith
  · intro i hi p hp x hx
    have hs := Finset.single_le_sum (fun i _ ↦ hC i)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
    exact (hbound i (p, x) ⟨hp, hx⟩).trans (by linarith)

/-- The vector-valued bound for a coefficient smooth on an open neighborhood of the compact
parameter-coordinate region. -/
theorem edge_smul_iteratedFDeriv_bound_on {c : ℝ} (hc : 0 < c) (j : ℕ)
    {B : E × ℝ → F} {V : Set (E × ℝ)} (hV : IsOpen V) (hB : ContDiffOn ℝ ∞ B V)
    {S : Set E} (hS : IsCompact S) (n : ℕ) {d : ℝ} (hd : 0 < d)
    (hSV : S ×ˢ Icc (0 : ℝ) d ⊆ V) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ i ≤ n, ∀ p ∈ S, ∀ x : ℝ, 0 < x → x ≤ d →
      ‖iteratedFDeriv ℝ i (fun y : E × ℝ ↦
        (FlatCutoff.edge c y.2 / y.2 ^ j) • B y) (p, x)‖ ≤
          C * FlatCutoff.edge c x / x ^ N := by
  obtain ⟨A, hA, N, hweight⟩ := edge_div_pow_jets_bound hc j n hd
  obtain ⟨D, hD, hcoef⟩ := compact_coefficient_jets_on hV hB hS n d hSV
  refine ⟨(2 : ℝ) ^ n * A * D, by positivity, N, ?_⟩
  intro i hi p hp x hx hxd
  have he := FlatCutoff.edge_nonneg c x
  have hy : (p, x) ∈ V := hSV ⟨hp, hx.le, hxd⟩
  have hw : ContDiff ℝ ∞ (fun y : E × ℝ ↦ FlatCutoff.edge c y.2 / y.2 ^ j) :=
    (FlatCutoff.edge_div_pow_contDiff hc j).comp contDiff_snd
  have hwbound : ∀ k ≤ i,
      ‖iteratedFDeriv ℝ k (fun y : E × ℝ ↦ FlatCutoff.edge c y.2 / y.2 ^ j) (p, x)‖ ≤
        A * FlatCutoff.edge c x / x ^ N := by
    intro k hk
    exact (norm_iteratedFDeriv_snd_le (FlatCutoff.edge_div_pow_contDiff hc j) k (p, x)).trans
      (hweight k (hk.trans hi) x hx hxd)
  have hprod :=
      norm_iteratedFDerivWithin_smul_le hw.contDiffOn hB hV.uniqueDiffOn hy
        (Core.natCast_le_infty i)
  simp only [iteratedFDerivWithin_of_isOpen _ hV hy] at hprod
  apply hprod.trans
  calc
    _ ≤ ∑ k ∈ Finset.range (i + 1), (i.choose k : ℝ) *
        (A * FlatCutoff.edge c x / x ^ N) * D := by
      apply Finset.sum_le_sum
      intro k hk
      have hki : k ≤ i := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (hwbound k hki) (Nat.cast_nonneg _))
        (hcoef (i - k) ((Nat.sub_le i k).trans hi) p hp x ⟨hx.le, hxd⟩)
        (norm_nonneg _) (by positivity)
    _ = ((2 : ℝ) ^ i * A * D) * FlatCutoff.edge c x / x ^ N := by
      rw [← Finset.sum_mul, ← Finset.sum_mul]
      have hsum : (∑ k ∈ Finset.range (i + 1), (i.choose k : ℝ)) = (2 : ℝ) ^ i := by
        exact_mod_cast Nat.sum_range_choose i
      rw [hsum]
      ring
    _ ≤ _ :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hi) hA.le)
            hD.le) he) (pow_nonneg hx.le N)

/-- Every joint derivative tensor of the weighted coefficient through order `n` is bounded by
`C · edge c x / x^N`, uniformly for parameters in a compact set. -/
theorem edge_mul_iteratedFDeriv_bound {c : ℝ} (hc : 0 < c) (j : ℕ)
    {B : E × ℝ → ℝ} (hB : ContDiff ℝ ∞ B) {S : Set E} (hS : IsCompact S)
    (n : ℕ) {d : ℝ} (hd : 0 < d) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ i ≤ n, ∀ p ∈ S, ∀ x : ℝ, 0 < x → x ≤ d →
      ‖iteratedFDeriv ℝ i (weighted c j B) (p, x)‖ ≤
        C * FlatCutoff.edge c x / x ^ N :=
  edge_smul_iteratedFDeriv_bound_on hc j isOpen_univ hB.contDiffOn hS n hd (subset_univ _)

end VectorCoefficients

end NavierStokes.EdgeWeightJets
